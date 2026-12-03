import MagicSquareResearch.CenterOffsetDenominatorProfile

/-! If the center has exactly four prime factors, every type group is one prime. -/
namespace MagicSquareCenter.OffsetDenominator.Profile
open ThreePrimeResidual GaussianWords PhaseRelations SquarefreeDoublePair

/-- Sorted entries B 1 and B 0 are the exceptional gcds. B 2 and B 3 are
the two primes remaining in the center that divide none of the offsets. -/
def FourPrimeTest (e : ℕ) (a b : ℤ) (σ : Equiv.Perm (Fin 4)) : Prop :=
  ∃ B : Fin 4 → ℕ, Grouped e a b σ B ∧ (∀ t, (B t).Prime) ∧ Function.Injective B ∧
    e/(offsetGCD e a b (σ.symm 2)*offsetGCD e a b (σ.symm 3))=B 2*B 3 ∧
    ∀ j, ¬B 2 ∣ (directions a b j).natAbs ∧ ¬B 3 ∣ (directions a b j).natAbs

theorem single_prime_groups {e : ℕ} (card : e.primeFactors.card=4) {F : e.primeFactors → Fin 4}
    (onto : Function.Surjective F) (t : Fin 4) : (primeGroup F t).Prime := by
  classical
  have inj := ((Fintype.bijective_iff_surjective_and_card F).2
    ⟨onto,by simpa using card⟩).1
  obtain ⟨i,I⟩ := onto t
  have fiber : Finset.univ.filter (fun l => F l=t)={i} := by
    ext l
    simp [←I,inj.eq_iff]
  rw [primeGroup,fiber,Finset.prod_singleton]
  exact (Nat.mem_primeFactors.mp i.property).1

theorem card_of_prime_product {e : ℕ} (p : Fin 4 → ℕ) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (E : e=∏ i, p i) : e.primeFactors.card=4 := by
  have nz : e≠0 := by rw [E]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => (prime i).ne_zero)
  let f (i : Fin 4) : e.primeFactors := ⟨p i,Nat.mem_primeFactors.mpr
    ⟨prime i,E ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ _),nz⟩⟩
  have onto : Function.Surjective f := by
    intro l
    obtain ⟨q,D,_⟩ := Nat.mem_primeFactors.mp l.property
    obtain ⟨j,_,J⟩ := (q.prime.dvd_finsetProd_iff p).mp (D.trans (dvd_of_eq E))
    exact ⟨j,Subtype.ext ((Nat.prime_dvd_prime_iff_eq q (prime j)).mp J).symm⟩
  have fi : Function.Injective f := fun _ _ H => inj (congrArg Subtype.val H)
  simpa using (Fintype.card_of_bijective (f:=f) ⟨fi,onto⟩).symm

variable {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
  (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
  (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
  (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
  (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
  (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)

include he sf prim distinct sq norm bound fit in
theorem four_prime_fixed_normal (card : e.primeFactors.card=4)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (K : coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) : FourPrimeTest e a b σ := by
  obtain ⟨F,onto,_,P⟩ := fixed_normal_groups he sf prim distinct sq π idx norm bound fit σ sg K
  let B := primeGroup F
  have pr : ∀ t, (B t).Prime := single_prime_groups card onto
  have inj : Function.Injective B := by
    intro t u eq
    by_contra ne
    have H := P.coprime ne
    change (B t).Coprime (B u) at H
    exact (pr t).not_dvd_one ((H.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl (B t)) (eq ▸ dvd_refl _)))
  refine ⟨B,P,pr,inj,?_,fun j => ⟨P.full_avoids (by decide : 2≤(2:Fin 4).val) (pr 2) (dvd_refl _) j,
    P.full_avoids (by decide : 2≤(3:Fin 4).val) (pr 3) (dvd_refl _) j⟩⟩
  rw [P.gcds 2,P.gcds 3]
  exact P.residual.2

include he sf prim distinct sq norm bound fit in
theorem pqrs_test (p : Fin 4 → ℕ) (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (E : e=∏ i, p i) (rank : (valuationMatrix e idx).rank≤3) :
    ∃ σ sg, coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧ FourPrimeTest e a b σ := by
  obtain ⟨σ,sg,K⟩ := normal_exists he sf prim distinct sq π idx norm bound fit rank
  exact ⟨σ,sg,K,four_prime_fixed_normal he sf prim distinct sq π idx norm bound fit
    (card_of_prime_product p prime inj E) σ sg K⟩

/-- On a physical edge the existing mod-eight condition applies to every
prime in its gcd group, independently of the size of that group. -/
theorem edge_group_prime {e p : ℕ} {a b : ℤ} (hp : p.Prime)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    {j : Fin 4} (edge : 2≤j.val) (dv : p ∣ offsetGCD e a b j) : p%8=1 := by
  have d : (p:ℤ) ∣ directions a b j := Int.natCast_dvd.mpr (dv.trans (Nat.gcd_dvd_right ..))
  apply primitive_center_edge_prime_mod_eight hp (dv.trans (Nat.gcd_dvd_left ..)) prim sq
  fin_cases j <;> first | exact Or.inl d | exact Or.inr d | norm_num at edge

#print axioms four_prime_fixed_normal
#print axioms pqrs_test
#print axioms edge_group_prime
end MagicSquareCenter.OffsetDenominator.Profile
