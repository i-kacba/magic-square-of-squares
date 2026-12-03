import MagicSquareResearch.TwoPrimeCenterEncoding
import MagicSquareResearch.ThreePrimeMagicNumbersPhysical

/-! Simultaneous Gaussian words for all four directions at any primitive center. -/
namespace MagicSquareCenter.GaussianWords
open ThreePrimeResidual MagicSquares.Witness

theorem factor_word {ι : Type*} [DecidableEq ι] (p k : ι → ℕ) (inj : Function.Injective p)
    (π : ι → G) (hp : ∀ i, (p i).Prime) (hn : ∀ i, (π i).norm.natAbs=p i)
    (s : Finset ι) (w : G) (norm : w.norm.natAbs=∏ i ∈ s, p i^(2*k i)) :
    ∃ (t : ι → ℕ) (u : G), (∀ i∈s, t i≤2*k i) ∧ u.norm.natAbs=1 ∧
      w=u*∏ i ∈ s, TwoPrimeCenter.block (π i) (k i) (t i) := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact ⟨fun _ => 0,w,by simp,by simpa using norm,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at norm
    have cop : ¬p i ∣ ∏ j ∈ s, p j^(2*k j) := by
      apply (hp i).prime.not_dvd_finsetProd
      intro j hj H
      exact hi (by rwa [inj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp ((hp i).dvd_of_dvd_pow H))])
    obtain ⟨a,A,y,ny,factor⟩ := gaussian_prime_block (hp i) (hn i) cop norm
    obtain ⟨t,u,bound,nu,words⟩ := ih y ny
    refine ⟨Function.update t i a,u,?_,nu,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · simpa using A
      · rw [Function.update_of_ne (by rintro rfl; exact hi mem)]
        exact bound j mem
    · rw [factor,words,Finset.prod_insert hi,Function.update_self]
      have rest : (∏ j ∈ s, TwoPrimeCenter.block (π j) (k j) (Function.update t i a j)) =
          ∏ j ∈ s, TwoPrimeCenter.block (π j) (k j) (t j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
      rw [rest,TwoPrimeCenter.block]
      ac_rfl

private theorem abs_unit {u : G} (U : u.norm.natAbs=1) (w : G) : |offset (u*w)|=|offset w| := by
  have E := GlobalQuartet.gaussPhase_eq_normalized_square (by decide : 0<1) (by simpa using U : u.norm.natAbs=1^2)
  have sign := GlobalQuartet.unit_phase_sign U
  rw [E] at sign
  simp only [Nat.cast_one,div_one] at sign
  have unit : u^2=1 ∨ u^2= -1 := by
    rcases sign with s|s
    · exact Or.inl (GaussianInt.toComplex_injective (by simpa using s))
    · exact Or.inr (GaussianInt.toComplex_injective (by simpa using s))
  rcases unit with s|s <;> simp [offset,mul_pow,s]

theorem physical_words {e : ℕ} {a b : ℤ} (he : 0<e) (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ∃ (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ i, normZ (π i)=(i:ℕ)) ∧ (∀ i j, idx i j ≤ 2*e.factorization i) ∧
      ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))| = |directions a b j| := by
  classical
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  choose π norm using fun i : e.primeFactors => GlobalQuartet.gaussian_factor_exists i (hp i).1
    (primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq)
  have N : e^2=∏ i : e.primeFactors, (i:ℕ)^(2*e.factorization i) := by
    calc e^2 = (∏ i : e.primeFactors, (i:ℕ)^(e.factorization i))^2 :=
          congrArg (·^2) (Nat.prod_primeFactors_coe_pow_factorization he.ne')
         _ = _ := by simp only [←Finset.prod_pow,←pow_mul,Nat.mul_comm]
  have col (j : Fin 4) : ∃ t : e.primeFactors → ℕ, (∀ i, t i≤2*e.factorization i) ∧
      |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (t i))|=|directions a b j| := by
    obtain ⟨⟨_,u,hu⟩,⟨_,v,hv⟩⟩ := PrimeSlopes.integer_grid_pair sq j
    obtain ⟨w,W,D⟩ := GlobalQuartet.square_pair_integer hu.symm hv.symm
    obtain ⟨t,unit,B,U,E⟩ := factor_word (fun i : e.primeFactors => (i:ℕ)) (fun i => e.factorization i)
      Subtype.val_injective π (fun i => (hp i).1) norm Finset.univ w (W.trans N)
    refine ⟨t,fun i => B i (Finset.mem_univ _),?_⟩
    rw [←abs_unit U,←E,offset,pow_two,D]
  choose t bound mag using col
  refine ⟨π,fun i j => t j i,?_,fun i j => bound j i,mag⟩
  intro i
  simpa only [normZ_eq,GaussianInt.abs_natCast_norm] using congrArg (fun n : ℕ => (n:ℤ)) (norm i)

#print axioms factor_word
#print axioms physical_words
end MagicSquareCenter.GaussianWords
