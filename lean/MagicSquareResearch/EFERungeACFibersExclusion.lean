import MagicSquareResearch.EFERungeACFibersBounds
import MagicSquareResearch.EFERungeACFibersSplitFace
import MagicSquareResearch.EFERungeACSmallPhysical
import MagicSquareResearch.EFERungeACSmallSymmetry

/-! All physical signed A/C determinants are nonzero. -/
namespace ThreePrimeResidual.EFERunge.ACFibers

open EFEPhaseFibers EFERungeAC

private def central (d s t v : Bool) : ℤ := 2*coefficientSum (halfTerms d s t v)

set_option maxRecDepth 8192 in
private theorem parity (d s t v : Bool) :
    antisymmetric d s t v = expectedAntisymmetric d s v := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

private theorem masses (d s t v : Bool) :
    limit d s t v = if d then 8 else if s=v then 62 else 50 := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem real_constants (s t v : Bool) (a : antisymmetric false s t v = false) (e : s=v) :
    central false s t v=22 ∨ central false s t v= -62 := by
  revert a e
  cases s <;> cases t <;> cases v <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem imaginary_constants (s t v : Bool) (a : antisymmetric false s t v = false) (e : s≠v) :
    central false s t v=2 ∨ central false s t v= -2 ∨
    central false s t v=6 ∨ central false s t v= -6 := by
  revert a e
  cases s <;> cases t <;> cases v <;> decide +kernel

private theorem abs_re_bound {z : G} {n : ℕ} (h : ‖(z:ℂ)‖≤(n:ℝ)) : |z.re| ≤ (n:ℤ) := by
  have H := (Complex.abs_re_le_norm (z:ℂ)).trans h
  rw [←GaussianInt.intCast_re] at H
  exact_mod_cast H

private theorem abs_im_bound {z : G} {n : ℕ} (h : ‖(z:ℂ)‖≤(n:ℝ)) : |z.im| ≤ (n:ℤ) := by
  have H := (Complex.abs_im_le_norm (z:ℂ)).trans h
  rw [←GaussianInt.intCast_im] at H
  exact_mod_cast H

private theorem real_component_dvd {z : G} {b : ℤ} (h : (64:G) ∣ z - (b:G)) : (64:ℤ) ∣ z.re-b := by
  obtain ⟨w,W⟩ := h
  refine ⟨w.re,?_⟩
  simpa [Zsqrtd.re_mul] using congrArg (fun w : G => w.re) W

private theorem imag_component_dvd {z : G} (h : (16:G) ∣ z) : (16:ℤ) ∣ z.im := by
  obtain ⟨w,W⟩ := h
  refine ⟨w.im,?_⟩
  simpa [Zsqrtd.im_mul] using congrArg (fun w : G => w.im) W

private theorem dvd_of_cast_square {p : ℕ} {k b : ℤ}
    (h : (k : ZMod (p^2))^2 = (b : ZMod (p^2))) : (p:ℤ)^2 ∣ k^2-b := by
  have e : ((k^2-b:ℤ):ZMod (p^2)) = 0 := by rw [Int.cast_sub,Int.cast_pow,h,sub_self]
  simpa only [Int.natCast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e

private theorem square_real {p : ℕ} {f : G →+* ZMod (p^2)} {z : G} {k : ℤ}
    (axis : z.im=0) (h : (f z)^2 = (k:ZMod (p^2))) :
    (p:ℤ)^2 ∣ z.re^2-k := by
  have e : z=(z.re:G) := by ext <;> simp [axis]
  have E : f z = (z.re:ZMod (p^2)) := by
    simpa only [map_intCast] using congrArg f e
  exact dvd_of_cast_square (by rwa [E] at h)

private theorem square_imag {p : ℕ} {f : G →+* ZMod (p^2)} {z : G} {k : ℤ}
    (axis : z.re=0) (h : (f z)^2 = -(k:ZMod (p^2))) :
    (p:ℤ)^2 ∣ z.im^2-k := by
  have e : z*z = (⟨-(z.im*z.im),0⟩:G) := by
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul,axis] <;> ring
  have E : (f z)^2 = -((z.im:ZMod (p^2))^2) := by
    calc
      (f z)^2 = f (z*z) := by simp only [map_mul,pow_two (f z)]
      _ = -((z.im:ZMod (p^2))^2) := by
        rw [e,←Zsqrtd.intCast_val,map_intCast,Int.cast_neg,Int.cast_mul,pow_two (z.im:ZMod (p^2))]
  exact dvd_of_cast_square (neg_injective (E.symm.trans h))

private theorem arithmetic (d s t v : Bool) {p : ℕ} (hp : p.Prime) (p5 : 5≤p)
    {k : ℤ} (bound : |k| ≤ (limit d s t v:ℤ))
    (cong : if antisymmetric d s t v then (16:ℤ) ∣ k else (64:ℤ) ∣ k-central d s t v)
    (divides : (p:ℤ)^2 ∣ k^2-squareTarget d s v) : False := by
  rw [masses] at bound
  cases d with
  | true =>
    have B : |k| ≤ 8 := by simpa using bound
    apply C_impossible p5 B
    cases v
    · exact Or.inl (by simpa [squareTarget] using divides)
    · exact Or.inr (by simpa [squareTarget,sub_neg_eq_add] using divides)
  | false =>
    by_cases sv : s=v
    · have B : |k| ≤ 62 := by simpa [sv] using bound
      apply real_A_impossible hp p5 B _ (by simpa [squareTarget,sv,sub_neg_eq_add] using divides)
      unfold realAResidue
      cases a : antisymmetric false s t v with
      | true =>
        simp [a] at cong
        exact Or.inr (Or.inr (Or.inr (Or.inr (Int.emod_eq_zero_of_dvd cong))))
      | false =>
        simp [a] at cong
        rcases real_constants s t v a sv with h|h <;> rw [h] at cong <;> omega
    · have B : |k| ≤ 50 := by simpa [sv] using bound
      obtain ⟨lo,hi⟩ := abs_le.mp B
      apply imaginary_A_impossible hp p5 B _ (by simpa [squareTarget,sv] using divides)
      unfold imaginaryAResidue
      cases a : antisymmetric false s t v with
      | true =>
        simp [a] at cong
        exact Or.inl (Int.emod_eq_zero_of_dvd cong)
      | false =>
        simp [a] at cong
        rcases imaginary_constants s t v a sv with h|h|h|h <;> rw [h] at cong <;> omega

/-- All sixteen signs, every representation and distinct odd prime norms. -/
theorem determinant_ne_zero (d s t v : Bool) {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pr : p≠r) (po : p%2=1) (ro : r%2=1)
    {a c : G} (na : normZ a=p) (nc : normZ c=r) :
    EFECoordinate.determinant (if d then .C else .A) a c s t v≠0 := by
  intro det
  obtain ⟨z,value,bound⟩ := bounded_value d s t v hp hr pr po ro na nc det
  have axis := dyadic_axis d s t v hp hr po ro na nc value
  have Fzero := curve_zero d s t v hp hr pr po na nc det
  obtain ⟨f,H⟩ := square_at_split_component d s t v hp hr pr po na nc Fzero value
  have p5 := odd_prime_norm_ge_five hp po na
  cases e : antisymmetric d s t v with
  | false =>
    simp [e] at axis
    have E : expectedAntisymmetric d s v = false := (parity d s t v).symm.trans e
    have D := square_real axis.1 (by simpa only [gaussianSquareTarget,E,if_false] using H)
    have C : (64:G) ∣ z - (central d s t v:G) := by
      simpa [central,Int.cast_mul] using axis.2
    exact arithmetic d s t v hp p5 (abs_re_bound bound)
      (by simpa [e] using real_component_dvd C) D
  | true =>
    simp [e] at axis
    have E : expectedAntisymmetric d s v = true := (parity d s t v).symm.trans e
    have D := square_imag axis.1 (by simpa only [gaussianSquareTarget,E,if_true,Int.cast_neg] using H)
    exact arithmetic d s t v hp p5 (abs_im_bound bound)
      (by simpa only [e,if_true] using imag_component_dvd axis.2) D

#print axioms determinant_ne_zero
end ThreePrimeResidual.EFERunge.ACFibers
