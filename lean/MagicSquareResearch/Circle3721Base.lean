import MagicSquareResearch.Secant35Dyadic
import MagicSquareResearch.CircleVariableSplit3721

/-! Halving on the upper component and rational points above the branch locus. -/
namespace Circle3721

def Allowed (d : ℚ) : Prop := d = -1 ∨ d = -71
def Upper (d x : ℚ) : Prop := 0 < x ∧ 0 < x-1296*d ∧ 0 < x-625*d
def Split (d x : ℚ) : Prop :=
  Upper d x ∧ IsSquare x ∧ IsSquare (x-1296*d) ∧ IsSquare (x-625*d)
def Curve (d x y : ℚ) : Prop := y^2 = x*(x-1296*d)*(x-625*d)
def dup (d x : ℚ) : ℚ := (x^2-1296*d*(625*d))^2 / (4*x*(x-1296*d)*(x-625*d))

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
  have ua : u-1296*d=(q+p)*(q+r) := by dsimp [u]; linear_combination hq-hp
  have ub : u-625*d=(r+p)*(r+q) := by dsimp [u]; linear_combination hr-hp
  have yp : 0 < y := by dsimp [y,u]; positivity
  have he : Curve d u y := by unfold Curve; rw [ua,ub]; dsimp [u,y]; ring
  have da : p^2-q^2=1296*d := by linarith only [hp,hq]
  have db : p^2-r^2=625*d := by linarith only [hp,hr]
  have dn : u^2-1296*d*(625*d)=2*p*y := by
    calc
      _ = u^2-(p^2-q^2)*(p^2-r^2) := by rw [da,db]
      _ = _ := by dsimp [u,y]; ring
  refine ⟨u,y,⟨by dsimp [u]; positivity,by rw [ua]; positivity,by rw [ub]; positivity⟩,yp,he,?_⟩
  have hd : 4*u*(u-1296*d)*(u-625*d)=4*y^2 := by unfold Curve at he; linear_combination -4*he
  rw [dup,dn,hd,hp]
  field_simp [yp.ne']
  ring

theorem dup_sq {d x y : ℚ} (h : Curve d x y) (hy : y ≠ 0) :
    dup d x = ((x^2-(900*d)^2)/(2*y))^2 ∧
    dup d x-1296*d = (((x-1296*d)^2-869616*d^2)/(2*y))^2 ∧
    dup d x-625*d = (((x-625*d)^2+419375*d^2)/(2*y))^2 := by
  have he : 4*x*(x-1296*d)*(x-625*d)=(2*y)^2 := by unfold Curve at h; linear_combination -4*h
  unfold Curve at h
  unfold dup
  rw [he]
  refine ⟨?_,?_,?_⟩ <;> rw [div_pow] <;> field_simp [hy] <;> (try rw [h]) <;> ring

theorem dual_points_of_no_split (ns : ∀ d x, Allowed d → ¬ Split d x)
    {d x y : ℚ} (hd : Allowed d) (h : Curve d x y) (hy : y≠0) :
    d= -1 ∧ (x=900 ∨ x= -900) := by
  obtain ⟨eq,a,b⟩ := dup_sq h hy
  have neg : d<0 := by rcases hd with hd|hd <;> rw [hd] <;> norm_num
  have nn : 0≤dup d x := eq ▸ sq_nonneg _
  have van : dup d x=0 := by
    by_contra ne
    exact ns d _ hd ⟨⟨lt_of_le_of_ne nn (Ne.symm ne),by linarith,by linarith⟩,
      (isSquare_iff_exists_sq _).mpr ⟨_,eq⟩,(isSquare_iff_exists_sq _).mpr ⟨_,a⟩,
      (isSquare_iff_exists_sq _).mpr ⟨_,b⟩⟩
  rw [eq] at van
  have e := (div_eq_zero_iff.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp van)).resolve_right
    (mul_ne_zero (by norm_num) hy)
  have both := eq_or_eq_neg_of_sq_eq_sq x (900*d) (sub_eq_zero.mp e)
  have sq : IsSquare (x*(x-1296*d)*(x-625*d)) := (isSquare_iff_exists_sq _).mpr ⟨y,h.symm⟩
  rcases hd with hd|hd <;> subst d <;> rcases both with a|a <;> subst x <;>
    first | decide +kernel | (exfalso; revert sq; decide +kernel)

/-- Shift the original point to its smallest root, apply the 2-isogeny, and
scale by (4,8). Both twists reach the same pair of reduced models. -/
theorem points_of_no_split (ns : ∀ d x, Allowed d → ¬ Split d x) :
    MagicSquareCircleVariableSplit.Points3721 := by
  intro d x y hd H yn
  let u := x-3721*d
  have U : y^2 = u*(u+121*d)*(u+3721*d) := by dsimp [u]; linear_combination H
  have un : u≠0 := by intro h; rw [h,zero_mul,zero_mul] at U; exact yn (sq_eq_zero_iff.mp U)
  let X := (y/(2*u))^2
  let Y := y*(u^2-450241*d^2)/(8*u^2)
  have xp : 0<X := sq_pos_of_ne_zero (div_ne_zero yn (mul_ne_zero (by norm_num) un))
  have eq : Curve d X Y := by
    have hx : X=(u+121*d)*(u+3721*d)/(4*u) := by
      dsimp [X]; rw [div_pow,U]; field_simp [un]; ring
    unfold Curve; rw [hx]; dsimp [Y]; rw [div_pow,mul_pow,U]; field_simp [un]; ring
  have dn : d<0 := by rcases hd with t|t <;> rw [t] <;> norm_num
  have yp : 0<Y^2 := by rw [eq]; exact mul_pos (mul_pos xp (by linarith)) (by linarith)
  have ⟨hd1,hx⟩ := dual_points_of_no_split ns hd eq (fun e => by simp [e] at yp)
  refine ⟨hd1,?_⟩
  have hx' : X=900 := hx.resolve_right (by linarith)
  dsimp [X] at hx'
  rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) un))] at hx'
  have fact : u*((x-3660)*(x+3660))=0 := by dsimp [u] at *; subst d; linear_combination hx'-U
  rcases mul_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left un) with pos|neg
  · exact Or.inl (sub_eq_zero.mp pos)
  · right; linarith

end Circle3721
