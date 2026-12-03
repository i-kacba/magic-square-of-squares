import MagicSquareResearch.Corner5544Pairing
import MagicSquareResearch.Secant35Dyadic

/-! Explicit halving on the shifted reciprocal curve at 5544/7225. -/
namespace MagicSquareRank5544

open MagicSquareCorner5544 MagicSquareDescent195

abbrev e : ℚ := 2175183219209
abbrev f : ℚ := 58081025406250

def OnCurve (x y : ℚ) : Prop := y ^ 2 = x * (x-e) * (x-f)
def Split (x : ℚ) : Prop := f < x ∧ IsSquare x ∧ IsSquare (x-e) ∧ IsSquare (x-f)
def dup (x : ℚ) : ℚ := (x ^ 2 - e*f) ^ 2 / (4*x*(x-e)*(x-f))

/-- The dual quartic sieve upgrades one square to three. -/
theorem split_of_square {x y : ℚ} (h : OnCurve x y) (hy : y ≠ 0)
    (hs : IsSquare x) : Split x := by
  obtain ⟨s, hs⟩ := hs.exists_sq
  have hn : x * (x-e) * (x-f) ≠ 0 := h ▸ pow_ne_zero _ hy
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  have hf := (mul_ne_zero_iff.mp hn).2
  have hs0 : s ≠ 0 := fun eq => hx (by simp [hs, eq])
  let z := 2*x-e-f+2*y/s
  have disc : (y/s)^2 = (x-e)*(x-f) := by
    rw [div_pow, ← hs]
    exact (div_eq_iff hx).mpr (by unfold OnCurve at h; linear_combination h)
  have quad : z^2 -(4*x-2*e-2*f)*z+(f-e)^2 = 0 := by
    dsimp [z]
    rw [show 2*y/s = 2*(y/s) by ring]
    linear_combination 4*disc
  have hz : z ≠ 0 := by intro eq; norm_num [eq, e, f] at quad
  have dual : (2*s*z)^2 = z^3 + (a' : ℚ)*z^2 + (b' : ℚ)*z := by
    rw [mul_pow, mul_pow, ← hs]
    norm_num [a', b', e, f] at quad ⊢
    linear_combination -z*quad
  obtain ⟨d,hd,dvd,hq,t,ht⟩ := quartic_of_point hz dual
  have h1 := isogenous_classes hd dvd hq
  have zsq : z = t^2 := by simpa [h1] using ht
  have ht0 : t ≠ 0 := fun eq => hz (by simp [zsq, eq])
  have sqe : x-e = ((z+(f-e))/(2*t))^2 := by
    rw [div_pow, mul_pow, ← zsq]
    field_simp
    linear_combination -quad
  have sqf : x-f = ((z-(f-e))/(2*t))^2 := by
    rw [div_pow, mul_pow, ← zsq]
    field_simp
    linear_combination -quad
  have xf : f < x := by
    have := sq_nonneg ((z-(f-e))/(2*t))
    linarith [lt_of_le_of_ne (by linarith : 0 ≤ x-f) (Ne.symm hf)]
  exact ⟨xf, (isSquare_iff_exists_sq _).mpr ⟨s, hs⟩,
    (isSquare_iff_exists_sq _).mpr ⟨_,sqe⟩, (isSquare_iff_exists_sq _).mpr ⟨_,sqf⟩⟩

/-- The four sign choices in the classical square-root formula yield halves.
One choice suffices for descent. -/
theorem half_of_split {x : ℚ} (h : Split x) :
    ∃ u v : ℚ, OnCurve u v ∧ v ≠ 0 ∧ dup u = x := by
  obtain ⟨_,h0,h1,h2⟩ := h
  obtain ⟨s,hs⟩ := h0.exists_sq
  obtain ⟨r,hr⟩ := h1.exists_sq
  obtain ⟨t,ht⟩ := h2.exists_sq
  have he : e = s^2-r^2 := by linarith
  have hf : f = s^2-t^2 := by linarith
  have sr : s+r ≠ 0 := by intro eq; have z := mul_eq_zero_of_left eq (s-r); nlinarith only [z,he,show (0:ℚ)<e by norm_num [e]]
  have st : s+t ≠ 0 := by intro eq; have z := mul_eq_zero_of_left eq (s-t); nlinarith only [z,hf,show (0:ℚ)<f by norm_num [f]]
  have rt : r+t ≠ 0 := by intro eq; have z := mul_eq_zero_of_left eq (r-t); nlinarith only [z,he,hf, show e<f by norm_num [e,f]]
  let u := (s+r)*(s+t)
  let v := u*(r+t)
  have v0 : v ≠ 0 := mul_ne_zero (mul_ne_zero sr st) rt
  have ue : u-e = (s+r)*(r+t) := by dsimp [u]; rw [he]; ring
  have uf : u-f = (s+t)*(r+t) := by dsimp [u]; rw [hf]; ring
  have oncurve : OnCurve u v := by unfold OnCurve; rw [ue,uf]; dsimp [v,u]; ring
  refine ⟨u,v,oncurve,v0,?_⟩
  have nu : u^2-e*f = 2*s*v := by dsimp [v,u]; rw [he,hf]; ring
  rw [dup,nu,show 4*u*(u-e)*(u-f) = 4*v^2 by unfold OnCurve at oncurve; linear_combination -4*oncurve, hs]
  field_simp
  ring

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

/-- Doubling a split point strictly increases the denominator measure. -/
theorem dup_valuation {x : ℚ} (h : Split x) :
    (-v₂ x).toNat < (-v₂ (dup x)).toNat := by
  obtain ⟨xf,hs,he,_⟩ := h
  have ef : e < f := by norm_num [e,f]
  have ep : 0 < e := by norm_num [e]
  have xp : 0 < x := lt_trans ep (lt_trans ef xf)
  have xe : 0 < x-e := sub_pos.mpr (lt_trans ef xf)
  have xfp : 0 < x-f := sub_pos.mpr xf
  have hn : x^2-e*f ≠ 0 := by
    have h1 := mul_lt_mul_of_pos_right (lt_trans ef xf) (show 0<f by norm_num [f])
    have h2 := mul_lt_mul_of_pos_left xf xp
    nlinarith only [h1,h2]
  have vd : v₂ (dup x) =
      2*v₂ (x^2-e*f)-(2+v₂ x+v₂ (x-e)+v₂ (x-f)) := by
    rw [dup,padicValRat.div (pow_ne_zero _ hn) (by positivity),padicValRat.pow,
      padicValRat.mul (by positivity) xfp.ne',padicValRat.mul (by positivity) xe.ne',
      padicValRat.mul (by norm_num) xp.ne',show v₂ 4 = 2 by decide +kernel]
    norm_num
  have ve : v₂ e = 0 := by decide +kernel
  have vf : v₂ f = 1 := by decide +kernel
  have vef : v₂ (e*f) = 1 := by rw [padicValRat.mul (by norm_num [e]) (by norm_num [f]),ve,vf]; decide
  have ve0 : e ≠ 0 := ep.ne'
  have vf0 : f ≠ 0 := by norm_num [f]
  have euse (hx : v₂ x ≤ 0) : v₂ (x-f) = v₂ x :=
    MagicSquareSecant35.v_sub_lt xfp.ne' xp.ne' vf0 (by rw [vf]; omega)
  have nuse (hx : v₂ x ≤ 0) : v₂ (x^2-e*f) = v₂ (x^2) :=
    MagicSquareSecant35.v_sub_lt hn (pow_ne_zero _ xp.ne') (mul_ne_zero ve0 vf0)
      (by rw [padicValRat.pow,vef]; norm_num; omega)
  by_cases hv : v₂ x < 0
  · have eval := MagicSquareSecant35.v_sub_lt xe.ne' xp.ne' ve0 (by rwa [ve])
    rw [eval,euse hv.le,nuse hv.le,padicValRat.pow] at vd
    norm_num at vd
    omega
  · have vu := MagicSquareSecant35.integral_square_unit 2175183219209
        (by decide +kernel) hs he (le_of_not_gt hv)
    have low := padicValRat.min_le_padicValRat_add (p:=2)
      (show x + -e ≠ 0 by simpa only [← sub_eq_add_neg] using xe.ne')
    rw [padicValRat.neg,ve,vu,min_self,← sub_eq_add_neg] at low
    change 0 ≤ v₂ (x-2175183219209) at low
    rw [euse vu.le,nuse vu.le,padicValRat.pow,vu] at vd
    change v₂ (dup x) = 2 * (↑2 * 0) - (2 + 0 + v₂ (x-2175183219209) + 0) at vd
    norm_num only [Int.reduceNeg, Int.reduceAdd, mul_zero, zero_add, add_zero, zero_sub] at vd
    omega

#print axioms split_of_square
#print axioms half_of_split
#print axioms dup_valuation

end MagicSquareRank5544

