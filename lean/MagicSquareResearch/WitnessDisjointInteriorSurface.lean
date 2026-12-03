import MagicSquareResearch.WitnessDoubleInteriorTwoFree

/-! Uniform axis exclusions and the full physical phase restriction at seven. -/
namespace MagicSquareCenter.Witness.DisjointInteriorSurface

open ThreePrimeResidual

private theorem prime_not_square {p : ℕ} (hp : p.Prime) (n : ℕ) : p≠n^2 := by
  intro h
  have dv : n ∣ p := by rw [h,pow_two]; exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp dv with e|e
  · simp [e] at h
    exact hp.ne_one h
  · rw [e] at h
    have hp2 := hp.two_le
    nlinarith

/-- The squared generator misses both projective axes, and its norm is nonzero. -/
theorem physical_square_nonvanishing {p : ℕ} {P : G} (hp : p.Prime) (odd : p%2=1)
    (norm : normZ P=(p:ℤ)) : (P^2).re≠0 ∧ (P^2).im≠0 ∧ normZ (P^2)≠0 := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have r : (P^2).re=normZ P-2*P.im^2 := by
      simp [normZ,pow_two,Zsqrtd.re_mul] <;> ring
    have o : (p:ℤ)%2=1 := by exact_mod_cast odd
    rw [h,norm] at r
    omega
  · intro h
    have r : (P^2).im=2*P.re*P.im := by
      simp [pow_two,Zsqrtd.im_mul] <;> ring
    have E : 2*P.re*P.im=0 := (h ▸ r).symm
    rcases mul_eq_zero.mp E with x|r
    · have r := (mul_eq_zero.mp x).resolve_left (by decide : (2:ℤ)≠0)
      have n : (p:ℤ)=P.im^2 := by simpa [normZ,r] using norm.symm
      exact prime_not_square hp P.im.natAbs (by simpa [Int.natAbs_pow] using congrArg Int.natAbs n)
    · have n : (p:ℤ)=P.re^2 := by simpa [normZ,r] using norm.symm
      exact prime_not_square hp P.re.natAbs (by simpa [Int.natAbs_pow] using congrArg Int.natAbs n)
  · rw [normZ_pow,norm]
    exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)

private abbrev F := ZMod 7

private def Allowed (vertical : Bool) (k x : F) : Prop :=
  if vertical then x=k ∨ x= -k else x=0

private def dirs (a b : F) : Fin 4 → F := ![a,b,a+b,a-b]

set_option maxRecDepth 8192 in
/-- `u,v,w` record the axes of the three fourth powers. A depth-two
interior changes the projection axis precisely when its fourth power is vertical. -/
theorem distinct_interior_phases : ∀ j k : Fin 4, j≠k → ∀ (u v w : Bool) (m a b : F), m≠0 →
    (∀ i, Allowed (w ^^ (u && decide (i=j)) ^^ (v && decide (i=k))) m (dirs a b i)) →
    (u=false ∧ v=false ∧ w=false) ∨
      (u=true ∧ v=false ∧ w=true ∧ j.val<2) ∨
      (u=false ∧ v=true ∧ w=true ∧ k.val<2) := by
  intro j
  fin_cases j <;> unfold Allowed <;> decide +kernel

#print axioms physical_square_nonvanishing
#print axioms distinct_interior_phases

end MagicSquareCenter.Witness.DisjointInteriorSurface
