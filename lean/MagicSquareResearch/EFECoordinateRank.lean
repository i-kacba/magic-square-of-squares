import Mathlib

namespace EFECoordinateRank

def squareConditions {R : Type*} [CommRing R] (a b c d e : R) : Prop :=
  8*a^2*d = b*(4*a*c-b^2) ∧ 64*a^3*e = (4*a*c-b^2)^2

/-- Algebraic test for the normalized quartic to be a scalar times a square. -/
theorem square_conditions_iff {K : Type*} [Field K] (a b c d e : K)
    (ha : a ≠ 0) (h2 : (2 : K) ≠ 0) :
    squareConditions a b c d e ↔
      ∃ s t : K, b=2*a*s ∧ c=a*(s^2+2*t) ∧ d=2*a*s*t ∧ e=a*t^2 := by
  constructor
  · rintro ⟨hd,he⟩
    have h8 : (8 : K) ≠ 0 := by
      rw [← show (2:K)^3=8 by ring]
      exact pow_ne_zero 3 h2
    have h64 : (64 : K) ≠ 0 := by
      rw [← show (2:K)^6=64 by ring]
      exact pow_ne_zero 6 h2
    let s := b/(2*a)
    let t := (4*a*c-b^2)/(8*a^2)
    have hsa : 2*a*s=b := mul_div_cancel₀ _ (mul_ne_zero h2 ha)
    have hta : 8*a^2*t=4*a*c-b^2 := mul_div_cancel₀ _ (mul_ne_zero h8 (pow_ne_zero 2 ha))
    refine ⟨s,t,hsa.symm,?_,?_,?_⟩
    · have h4 : (4 : K) ≠ 0 := by
        rw [← show (2:K)^2=4 by ring]
        exact pow_ne_zero 2 h2
      apply mul_left_cancel₀ (mul_ne_zero h4 ha)
      linear_combination -hta - (b+2*a*s)*hsa
    · apply mul_left_cancel₀ (mul_ne_zero h8 (pow_ne_zero 2 ha))
      linear_combination hd - b*hta - 8*a^2*t*hsa
    · apply mul_left_cancel₀ (mul_ne_zero h64 (pow_ne_zero 3 ha))
      have hsquare : (4*a*c-b^2)^2 = (8*a^2*t)^2 := by rw [hta]
      linear_combination he+hsquare
  · rintro ⟨s,t,rfl,rfl,rfl,rfl⟩
    constructor <;> ring

/-- The order-nine Frobenius polynomial controls fixed vectors on actual 2-torsion. -/
theorem phi9_endomorphism {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : Module.End (ZMod 2) M) (h : F^6+F^3+1=0) :
    F^9=1 ∧ ∀ x : M, (F^3) x=x → x=0 := by
  refine ⟨?_,?_⟩
  · have hd : (F^3-1)*(F^6+F^3+1) = F^9-1 := by noncomm_ring
    rw [h,mul_zero] at hd
    exact sub_eq_zero.mp hd.symm
  · intro x hx
    have h6 : (F^6) x = x := by
      rw [show (6:ℕ)=3+3 by decide,pow_add,Module.End.mul_apply,hx,hx]
    have hz := congrArg (fun T : Module.End (ZMod 2) M => T x) h
    simp only [LinearMap.add_apply,Module.End.one_apply,LinearMap.zero_apply,hx,h6] at hz
    have hxx : x+x=0 := by
      rw [← two_smul (ZMod 2) x, show (2:ZMod 2)=0 by decide,zero_smul]
    simpa only [hxx,zero_add] using hz

theorem no_four_from_nine_orbits {singles cycles : ℕ} (h : singles ≤ 1) :
    singles+9*cycles ≠ 4 := by omega

/-- Nontrivial proper blocks in the transitive 28-point action would contain
the unique fixed point and have size 1 modulo 9. -/
theorem no_proper_bitangent_block {k m : ℕ} (hk : k = 1+9*m) (hd : k ∣ 28) :
    k=1 ∨ k=28 := by
  have hb : k ≤ 28 := Nat.le_of_dvd (by decide) hd
  have hw : k=1 ∨ k=10 ∨ k=19 ∨ k=28 := by omega
  rcases hw with h | h | h | h
  · exact Or.inl h
  · rw [h] at hd
    norm_num at hd
  · rw [h] at hd
    norm_num at hd
  · exact Or.inr h

/-- At one auxiliary prime all factors have degree seven. At the other
there are three factors of degree nine and a single linear factor. -/
theorem total_degree_by_two_frobenius_fibers {k a b : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 3) (hk : k=a+9*b) (hd : 7 ∣ k) : k=0 ∨ k=28 := by
  obtain ⟨d, hd⟩ := hd
  interval_cases a <;> interval_cases b <;> omega

#print axioms square_conditions_iff
#print axioms phi9_endomorphism
#print axioms no_four_from_nine_orbits
#print axioms no_proper_bitangent_block
#print axioms total_degree_by_two_frobenius_fibers

end EFECoordinateRank
