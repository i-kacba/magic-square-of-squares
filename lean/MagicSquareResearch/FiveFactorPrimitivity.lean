import MagicSquareResearch.CenterPrimeSupport

/-! Primitivity at the smallest possible multiplicity for a three-prime center. -/
namespace MagicSquareCenter

/-- At most five prime factors counted with multiplicity and at most three
distinct prime factors leave no factor available for a common scale. -/
theorem primitive_of_five_factors_three_primes {e : ℕ} {a b : ℤ} (he : 0<e)
    (five : e.primeFactorsList.length≤5) (three : e.primeFactors.card≤3)
    (I : (grid ((e:ℤ)^2) a b).Injective2)
    (S : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : Primitive (grid ((e:ℤ)^2) a b) := by
  intro p hp all
  obtain ⟨d,x,y,eq,pos,_,J,T,_⟩ := centered_divide_prime hp he I S all
  have ds := center_prime_support (show AdmissibleCenter d from ⟨x,y,pos,J,T⟩)
  have incl : (splitPrimeFactors d).toFinset⊆e.primeFactors := by
    intro q mem
    have facts := (Nat.mem_primeFactorsList pos.ne').mp (List.mem_filter.mp (List.mem_toFinset.mp mem)).1
    exact Nat.mem_primeFactors.mpr ⟨facts.1,facts.2.trans (eq ▸ dvd_mul_left d p),he.ne'⟩
  have le := (Finset.card_le_card incl).trans three
  have lower := ds.2.2 (le_antisymm le ds.1)
  have len : (splitPrimeFactors d).length≤d.primeFactorsList.length := List.length_filter_le _ _
  have E := (Nat.perm_primeFactorsList_mul hp.ne_zero pos.ne').length_eq
  rw [←eq,Nat.primeFactorsList_prime hp] at E
  simp at E
  omega

/-- This covers both p³qr and p²q²r for any order of the three factors.
Primitivity is a consequence of the eight lines and the square cells. -/
theorem primitive_three_prime_powers_of_total_five {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r i j k : ℕ} (center : g 1 1=(e:ℤ)^2) (root : e=p^i*q^j*r^k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (cap : i+j+k≤5) : Primitive g := by
  have pos : 0<e := root ▸ Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr.pos _)
  have normal : g=grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) :=
    ((lines_iff g s).mp lines).2.trans (congrArg (fun m => grid m (g 0 0-g 1 1) (g 0 2-g 1 1)) center)
  have length_mul {n m : ℕ} (N : n≠0) (M : m≠0) :
      (n*m).primeFactorsList.length = n.primeFactorsList.length + m.primeFactorsList.length := by
    simpa using (Nat.perm_primeFactorsList_mul N M).length_eq
  have five : e.primeFactorsList.length≤5 := by
    simpa [root,length_mul,hp.ne_zero,hq.ne_zero,hr.ne_zero,hp.primeFactorsList_pow,hq.primeFactorsList_pow,
      hr.primeFactorsList_pow] using (show i+j+k≤5 from cap)
  have subset : e.primeFactors⊆{p,q,r} := by
    intro t mem
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp mem
    rw [root] at dvd
    rcases pr.dvd_mul.mp dvd with pq|R
    · rcases pr.dvd_mul.mp pq with P|Q
      · simp [(Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow P)]
      · simp [(Nat.prime_dvd_prime_iff_eq pr hq).mp (pr.dvd_of_dvd_pow Q)]
    · simp [(Nat.prime_dvd_prime_iff_eq pr hr).mp (pr.dvd_of_dvd_pow R)]
  have three := (Finset.card_le_card subset).trans (show ({p,q,r}:Finset ℕ).card≤3 by
    calc _ ≤ ({q,r}:Finset ℕ).card+1 := Finset.card_insert_le ..
         _ ≤ (({r}:Finset ℕ).card+1)+1 := by gcongr; exact Finset.card_insert_le ..
         _ = 3 := by simp)
  rw [normal]
  exact primitive_of_five_factors_three_primes pos five three (normal ▸ distinct) (normal ▸ sq)

#print axioms primitive_of_five_factors_three_primes
#print axioms primitive_three_prime_powers_of_total_five
end MagicSquareCenter
