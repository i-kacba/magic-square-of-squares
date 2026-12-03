import MagicSquareResearch.TwistPair
import MagicSquareResearch.Secant35
import MagicSquareResearch.Descent195Halving

/-! Known descents exclude whole parameter fibers; the two individual twists can also both pass. -/
namespace MagicSquareTwistPair
open MagicSquareRationalParameters MagicSquareCircleAxis

private theorem no_five {X : ℚ} : ¬Split 5 (-1) X := by
  rintro ⟨_,_,p4,s0,s1,s4⟩
  apply MagicSquareDescent195.no_split X
  norm_num at p4 s1 s4
  exact ⟨by linarith,s0,by convert s1 using 1; ring,by convert s4 using 1; ring⟩

private theorem no_four_thirds {X : ℚ} : ¬Split (4/3) (-1) X := by
  rintro ⟨_,_,p4,s0,s1,s4⟩
  apply MagicSquareSecant35.no_split (81*X)
  have s81 : IsSquare (81:ℚ) := by decide +kernel
  norm_num at p4
  refine ⟨by linarith,s81.mul s0,?_,?_⟩
  · rw [show 81*X-81=81*(X+(-1)) by ring]
    exact s81.mul s1
  · rw [show 81*X-256=81*(X+(-1)*(4/3:ℚ)^4) by ring]
    exact s81.mul s4

def PossibleAxis (x : ℚ) : Prop := x ≠ 5 ∧ x ≠ 4/3 ∧ x ≠ 3/2 ∧ x ≠ 7

private theorem restrict_axis {x : ℚ} (c : Both x ∧ Both (mob x)) : PossibleAxis x := by
  obtain ⟨⟨_,X,h⟩,⟨_,Z,j⟩⟩ := c
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl
  · exact no_five h
  · exact no_four_thirds h
  · exact no_five (by simpa only [show mob (3/2)=5 by norm_num [mob]] using j)
  · exact no_four_thirds (by simpa only [show mob 7=4/3 by norm_num [mob]] using j)

theorem excluded_fibers {x y : ℚ}
    (h : Tests ((x^2+1)*(y^2+1)) ((x^2-1)*(2*y)) ((2*x)*(y^2-1))) :
    PossibleAxis x ∧ PossibleAxis y := by
  refine ⟨restrict_axis (simultaneous_twists h),restrict_axis (simultaneous_twists (y:=x) ?_)⟩
  obtain ⟨a,b,c,ac,bd⟩ := h
  simpa [Tests,mul_comm] using (show Tests ((x^2+1)*(y^2+1)) ((2*x)*(y^2-1)) ((x^2-1)*(2*y)) from
    ⟨b,a,c,bd,ac⟩)

/-- Doubling two concrete points gives split abscissae of both signs. -/
theorem split_control : Both (8/3) := by
  let doubleX (u v : ℚ) := ((u^2-81*4096)/(18*v))^2
  exact ⟨⟨doubleX (-3456) 86400,by unfold Split; decide +kernel⟩,
    ⟨doubleX (34733031424/8450649) (375413317959680/24566036643),by unfold Split; decide +kernel⟩⟩

private theorem table7 :
    ∀ r s : ZMod 7,
      let m := 73*(r^2+s^2)
      IsSquare m → Pair m (55*(2*r*s)) → Pair m (48*(r^2-s^2)) → r=0 ∧ s=0 := by
  unfold Pair IsSquare
  decide +kernel

theorem control_no_fiber (y : ℚ) : ¬ Parameters (8/3 : ℚ) 1 y 1 := by
  intro h
  have ds : (y.den:ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have hc := (normalize (m:=(8:ℚ)) (n:=3) (r:=(y.num:ℚ)) (s:=y.den) (by norm_num) ds).mpr
    (by simpa only [Rat.num_div_den] using h)
  have hi : Parameters (8:ℤ) 3 y.num y.den := (cast_parameters ..).mp (by simpa using hc)
  rcases hi with ⟨_,_,hm,⟨a,b⟩,⟨c,d⟩⟩
  norm_num at hm a b c d
  let f := Int.castRingHom (ZMod 7)
  have t := table7 (y.num:ZMod 7) (y.den:ZMod 7)
  have pairA := And.intro (a.map f) (b.map f)
  have pairB := And.intro (c.map f) (d.map f)
  obtain ⟨r,s⟩ := t (by simpa [f] using hm.map f)
    (by simpa [f,Pair] using pairA) (by simpa [f,Pair] using pairB)
  have g := Nat.dvd_gcd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp r))
    ((ZMod.natCast_eq_zero_iff ..).mp s)
  rw [y.reduced.gcd_eq_one] at g
  norm_num at g

#print axioms excluded_fibers
#print axioms split_control
#print axioms control_no_fiber
end MagicSquareTwistPair
