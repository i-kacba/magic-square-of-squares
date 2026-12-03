import MagicSquareResearch.Secant35Dyadic
import MagicSquareResearch.Circle289IndividualEndpoint

/-! Halving on the upper component and rational points above the branch locus. -/
namespace MagicSquareCircle289Twist

def Allowed (d : ℚ) : Prop := d = -1 ∨ d = 119 ∨ d = 161 ∨ d = -391
def Upper (d x : ℚ) : Prop := 0 < x ∧ 0 < x-64*d ∧ 0 < x-289*d
def Split (d x : ℚ) : Prop :=
  Upper d x ∧ IsSquare x ∧ IsSquare (x-64*d) ∧ IsSquare (x-289*d)
def Curve (d x y : ℚ) : Prop := y^2 = x*(x-64*d)*(x-289*d)
def dup (d x : ℚ) : ℚ := (x^2-64*d*(289*d))^2 / (4*x*(x-64*d)*(x-289*d))

private theorem pos_root {x : ℚ} (hp : 0 < x) (h : IsSquare x) :
    ∃ p : ℚ, 0 < p ∧ x=p^2 := by
  obtain ⟨r,hr⟩ := h.exists_sq
  exact ⟨|r|,abs_pos.mpr (fun e => hp.ne' (by simp [hr,e])),by rwa [sq_abs]⟩

theorem halve_split {d x : ℚ} (hx : Split d x) :
    ∃ u y : ℚ, Upper d u ∧ 0 < y ∧ Curve d u y ∧ dup d u = x := by
  obtain ⟨⟨xp,xa,xb⟩,sx,sa,sb⟩ := hx
  obtain ⟨p,pp,hp⟩ := pos_root xp sx
  obtain ⟨q,pq,hq⟩ := pos_root xa sa
  obtain ⟨r,pr,hr⟩ := pos_root xb sb
  let u := (p+q)*(p+r)
  let y := u*(q+r)
  have ua : u-64*d=(q+p)*(q+r) := by dsimp [u]; linear_combination hq-hp
  have ub : u-289*d=(r+p)*(r+q) := by dsimp [u]; linear_combination hr-hp
  have yp : 0 < y := by dsimp [y,u]; positivity
  have he : Curve d u y := by unfold Curve; rw [ua,ub]; dsimp [u,y]; ring
  have da : p^2-q^2=64*d := by linarith only [hp,hq]
  have db : p^2-r^2=289*d := by linarith only [hp,hr]
  have dn : u^2-64*d*(289*d)=2*p*y := by
    calc
      _ = u^2-(p^2-q^2)*(p^2-r^2) := by rw [da,db]
      _ = _ := by dsimp [u,y]; ring
  refine ⟨u,y,⟨by dsimp [u]; positivity,by rw [ua]; positivity,by rw [ub]; positivity⟩,yp,he,?_⟩
  have hd : 4*u*(u-64*d)*(u-289*d)=4*y^2 := by unfold Curve at he; linear_combination -4*he
  rw [dup,dn,hd,hp]
  field_simp [yp.ne']
  ring

theorem dup_sq {d x y : ℚ} (h : Curve d x y) (hy : y ≠ 0) :
    dup d x = ((x^2-(136*d)^2)/(2*y))^2 ∧
    dup d x-64*d = (((x-64*d)^2+14400*d^2)/(2*y))^2 ∧
    dup d x-289*d = (((x-289*d)^2-(255*d)^2)/(2*y))^2 := by
  have he : 4*x*(x-64*d)*(x-289*d)=(2*y)^2 := by unfold Curve at h; linear_combination -4*h
  unfold Curve at h
  unfold dup
  rw [he]
  refine ⟨?_,?_,?_⟩ <;> rw [div_pow] <;> field_simp [hy] <;> (try rw [h]) <;> ring

theorem twist_points_of_no_split (ns : ∀ d x, Allowed d → ¬ Split d x) :
    MagicSquareCircle289Individual.TwistPoints := by
  intro d x y hd h hy
  obtain ⟨h0,ha,hb⟩ := dup_sq (d := d) h hy
  have zero : dup d x = 0 ∨ dup d x-64*d=0 ∨ dup d x-289*d=0 := by
    by_contra! H
    exact ns d _ hd ⟨⟨by rw [h0] at *; exact lt_of_le_of_ne (sq_nonneg _) H.1.symm,
      by rw [ha] at *; exact lt_of_le_of_ne (sq_nonneg _) H.2.1.symm,
      by rw [hb] at *; exact lt_of_le_of_ne (sq_nonneg _) H.2.2.symm⟩,
      (isSquare_iff_exists_sq _).mpr ⟨_,h0⟩,(isSquare_iff_exists_sq _).mpr ⟨_,ha⟩,
      (isSquare_iff_exists_sq _).mpr ⟨_,hb⟩⟩
  have dn : d ≠ 0 := by rcases hd with H|H|H|H <;> rw [H] <;> norm_num
  have cand : x=136*d ∨ x= -(136*d) ∨ x=34*d ∨ x=544*d := by
    rcases zero with H|H|H
    · rw [h0] at H
      have e := (div_eq_zero_iff.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp H)).resolve_right
        (mul_ne_zero (by norm_num) hy)
      rcases eq_or_eq_neg_of_sq_eq_sq x (136*d) (sub_eq_zero.mp e) with h|h <;> tauto
    · rw [ha] at H
      have e := (div_eq_zero_iff.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp H)).resolve_right
        (mul_ne_zero (by norm_num) hy)
      nlinarith only [e,sq_nonneg (x-64*d),sq_pos_of_ne_zero dn]
    · rw [hb] at H
      have e := (div_eq_zero_iff.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp H)).resolve_right
        (mul_ne_zero (by norm_num) hy)
      rcases eq_or_eq_neg_of_sq_eq_sq (x-289*d) (255*d) (sub_eq_zero.mp e) with u|u
      · right; right; right; linarith
      · right; right; left; linarith
  have sq : IsSquare (x*(x-64*d)*(x-289*d)) := (isSquare_iff_exists_sq _).mpr ⟨y,h.symm⟩
  rcases hd with H|H|H|H <;> subst d <;> rcases cand with H|H|H|H <;> subst x <;> (first | (exfalso; revert sq; decide +kernel) | decide +kernel)

end MagicSquareCircle289Twist
