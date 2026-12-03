import MagicSquareResearch.ThreePrimeCenterDivisors
import MagicSquareResearch.HeightTests

/-! Removing factors supported away from the split primes of the center. -/
namespace MagicSquareCenter

/-- A primitive grid and its scale, with equality at every cell of the given grid. -/
theorem primitive_grid_factor {e : ℕ} {a b : ℤ} (pos : 0 < e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ∃ (d k : ℕ) (u v : ℤ), e = d*k ∧ 0 < d ∧
      (grid ((d:ℤ)^2) u v).Injective2 ∧
      (∀ i j, PositiveSquare (grid ((d:ℤ)^2) u v i j)) ∧ Primitive (grid ((d:ℤ)^2) u v) ∧
      ∀ i j, grid ((e:ℤ)^2) a b i j = (k:ℤ)^2 * grid ((d:ℤ)^2) u v i j := by
  induction e using Nat.strong_induction_on generalizing a b with
  | h e ih =>
    by_cases prim : Primitive (grid ((e:ℤ)^2) a b)
    · exact ⟨e,1,a,b,by simp,pos,inj,sq,prim,by simp⟩
    · unfold Primitive at prim
      push Not at prim
      obtain ⟨p,hp,all⟩ := prim
      obtain ⟨e',x,y,eq,p',lt,I,S,mul⟩ := centered_divide_prime hp pos inj sq all
      obtain ⟨d,k,u,v,eq',dp,J,T,P,N⟩ := ih e' lt p' I S
      refine ⟨d,p*k,u,v,by rw [eq,eq']; ring,dp,J,T,P,?_⟩
      intro i j
      rw [mul,N,Nat.cast_mul,mul_pow,mul_assoc]

/-- At every cell, a cofactor supported on primes other than 1 mod 4 divides
the square root with its full multiplicity in that cofactor. -/
theorem nonsplit_factor_divides_grid {n t : ℕ} {a b : ℤ}
    (outside : ∀ p : ℕ, p.Prime → p ∣ t → p%4 ≠ 1) (pos : 0 < n*t)
    (I : (grid (((n*t:ℕ):ℤ)^2) a b).Injective2)
    (S : ∀ i j, PositiveSquare (grid (((n*t:ℕ):ℤ)^2) a b i j)) :
    ∀ i j, (t:ℤ)^2 ∣ grid (((n*t:ℕ):ℤ)^2) a b i j := by
  obtain ⟨d,k,u,v,eq,_,_,T,P,scale⟩ := primitive_grid_factor pos I S
  have cop : t.Coprime d := by
    apply Nat.coprime_of_dvd'
    intro p hp pt pd
    exact (outside p hp pt (primitive_center_prime_mod_four hp pd P T)).elim
  have dvd : t ∣ d*k := eq ▸ dvd_mul_left t n
  have tk : t ∣ k := cop.dvd_of_dvd_mul_left dvd
  have tk' : (t:ℤ) ∣ (k:ℤ) := by exact_mod_cast tk
  intro i j
  rw [scale]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd tk' 2) _

/-- Admissibility depends only on the part supported at primes 1 mod 4.
The cofactor can include 2, inert primes, and arbitrary powers of either. -/
theorem admissible_iff_remove_nonsplit {n t : ℕ} (ht : 0 < t)
    (outside : ∀ p : ℕ, p.Prime → p ∣ t → p%4 ≠ 1) :
    AdmissibleCenter (n*t) ↔ AdmissibleCenter n := by
  constructor
  · intro H
    obtain ⟨d,D,⟨u,v,dp,I,S,P⟩⟩ := primitive_divisor H
    have cop : d.Coprime t := by
      apply Nat.coprime_of_dvd'
      intro p hp pd pt
      exact (outside p hp pt (primitive_center_prime_mod_four hp pd P S)).elim
    obtain ⟨k,eq⟩ := cop.dvd_of_dvd_mul_right D
    have np : 0<n := by
      obtain ⟨a,b,pos,_⟩ := H
      exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at pos)
    have kp : 0<k := Nat.pos_of_ne_zero (fun hz => by simp [eq,hz] at np)
    rw [eq,mul_comm]
    exact admissible_scale ⟨u,v,dp,I,S⟩ kp
  · intro H
    rw [mul_comm]
    exact admissible_scale H ht

/-- Keep each split prime with its original multiplicity. -/
def splitPrimeFactors (e : ℕ) : List ℕ := e.primeFactorsList.filter (fun p => p%4 = 1)

theorem admissible_iff_split_product {e : ℕ} (he : 0 < e) :
    AdmissibleCenter e ↔ AdmissibleCenter (splitPrimeFactors e).prod := by
  let L := e.primeFactorsList.filter (fun p => ¬ p%4 = 1)
  have eq : (splitPrimeFactors e).prod * L.prod = e := by
    simpa [splitPrimeFactors,L,Nat.prod_primeFactorsList he.ne'] using
      List.prod_map_filter_mul_prod_map_filter_not (fun p : ℕ => p%4=1) id e.primeFactorsList
  have pos : 0<L.prod := Nat.pos_of_ne_zero (fun hz => he.ne' (eq.symm.trans (by simp [hz])))
  have outside (p : ℕ) (hp : p.Prime) (pd : p ∣ L.prod) : p%4≠1 := by
    have mem : p∈L := mem_list_primes_of_dvd_prod hp.prime
      (fun q qm => (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp qm).1).prime) pd
    simpa using (List.mem_filter.mp mem).2
  calc
    AdmissibleCenter e ↔ AdmissibleCenter ((splitPrimeFactors e).prod * L.prod) := by rw [eq]
    _ ↔ _ := admissible_iff_remove_nonsplit pos outside

#print axioms admissible_iff_split_product
#print axioms primitive_grid_factor
#print axioms nonsplit_factor_divides_grid
#print axioms admissible_iff_remove_nonsplit
end MagicSquareCenter
