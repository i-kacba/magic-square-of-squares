import MagicSquareResearch.Circle289TwistBase

/-! Explicit translations by the rational torsion classes. -/
namespace MagicSquareCircle289Twist

def Classes (d x k j l : ℚ) : Prop :=
  ∃ p q r : ℚ, x=k*p^2 ∧ x-64*d=j*q^2 ∧ x-289*d=l*r^2

def UpperClasses : Prop := ∀ d u y, Allowed d → Upper d u → Curve d u y →
  Classes d u 1 1 1 ∨
    ((d=119 ∨ d=161) ∧ Classes d u d d 1) ∨
    (d= -391 ∧ Classes d u 1 391 391) ∨ (d= -1 ∧ Classes d u 34 2 17)

private theorem square_frac {a b k s t v : ℚ} (e : a=k*s^2) (f : b=k*t^2)
    (an : a≠0) (bn : b≠0) (w : ℚ) (hw : a*b*v=w^2) :
    IsSquare v := by
  refine (isSquare_iff_exists_sq _).mpr ⟨w/(k*s*t),?_⟩
  have hn : k*s*t≠0 := by
    have H : (k*s*t)^2≠0 := by rw [show (k*s*t)^2=a*b by rw [e,f]; ring]; exact mul_ne_zero an bn
    exact fun z => H (by simp [z])
  rw [div_pow,eq_div_iff (pow_ne_zero _ hn)]
  rw [show (k*s*t)^2=a*b by rw [e,f]; ring,mul_comm,hw]

theorem inversion {d x : ℚ} (hn : d≠0) (h : Upper d x) :
    dup d (64*d*(289*d)/x) = dup d x := by
  obtain ⟨xp,ap,bp⟩ := h
  have h1 : 64*d*(289*d)/x-64*d= -64*d*(x-289*d)/x := by field_simp; ring
  have h2 : 64*d*(289*d)/x-289*d= -289*d*(x-64*d)/x := by field_simp; ring
  unfold dup
  rw [h1,h2]
  field_simp [xp.ne',ap.ne',bp.ne',hn]
  ring

private theorem from_sq {d x : ℚ} (nz : x*(x-64*d)*(x-289*d) ≠ 0)
    (h : IsSquare x) (a : IsSquare (x-64*d)) (b : IsSquare (x-289*d)) : Split d x := by
  obtain ⟨n,bn⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨xn,an⟩ := mul_ne_zero_iff.mp n
  exact ⟨⟨lt_of_le_of_ne h.nonneg xn.symm,lt_of_le_of_ne a.nonneg an.symm,
    lt_of_le_of_ne b.nonneg bn.symm⟩,h,a,b⟩

private theorem over_top {d u : ℚ} (dp : 0<d) (h : Upper d u) (c : Classes d u d d 1) :
    ∃ z, Split d z ∧ dup d z = dup d u := by
  obtain ⟨p,q,r,hp,hq,hr⟩ := c
  rw [one_mul] at hr
  obtain ⟨up,ap,bp⟩ := h
  let z := 289*d*(u-64*d)/(u-289*d)
  have za : z-64*d=225*d*u/(u-289*d) := by dsimp [z]; field_simp; ring
  have zb : z-289*d=65025*d^2/(u-289*d) := by dsimp [z]; field_simp; ring
  have zp : Upper d z := ⟨by dsimp [z]; positivity,by rw [za]; positivity,by rw [zb]; positivity⟩
  have sq : Split d z := by
    refine ⟨zp, (isSquare_iff_exists_sq _).mpr ⟨17*d*q/r,?_⟩,
      (isSquare_iff_exists_sq _).mpr ⟨15*d*p/r,?_⟩,(isSquare_iff_exists_sq _).mpr ⟨255*d/r,?_⟩⟩
    · dsimp [z]; rw [hq,hr]; ring
    · rw [za,hr,hp]; ring
    · rw [zb,hr]; ring
  refine ⟨z,sq,?_⟩
  unfold dup
  rw [za,zb]
  dsimp [z]
  field_simp [up.ne',ap.ne',bp.ne',dp.ne']
  ring

private theorem over_zero {u : ℚ} (h : Upper (-391) u) (c : Classes (-391) u 1 391 391) :
    ∃ z, Split (-391) z ∧ dup (-391) z = dup (-391) u := by
  obtain ⟨p,q,r,hp,hq,hr⟩ := c
  rw [one_mul] at hp
  obtain ⟨up,ap,bp⟩ := h
  let z := 64*(-391:ℚ)*(289*(-391))/u
  have za : z-64*(-391)=64*391*(u-289*(-391))/u := by dsimp [z]; field_simp; ring
  have zb : z-289*(-391)=289*391*(u-64*(-391))/u := by dsimp [z]; field_simp; ring
  have zp : Upper (-391) z := ⟨by dsimp [z]; positivity,by rw [za]; positivity,by rw [zb]; positivity⟩
  refine ⟨z,⟨zp,(isSquare_iff_exists_sq _).mpr ⟨136*391/p,?_⟩,
    (isSquare_iff_exists_sq _).mpr ⟨8*391*r/p,?_⟩,(isSquare_iff_exists_sq _).mpr ⟨17*391*q/p,?_⟩⟩,
    inversion (by norm_num) ⟨up,ap,bp⟩⟩
  · dsimp [z]; rw [hp]; ring
  · rw [za,hr,hp]; ring
  · rw [zb,hq,hp]; ring

private theorem over_four {x y : ℚ} (hx : Upper (-1) x) (hn : x≠136)
    (hy : Curve (-1) x y) (hy0 : y≠0) (hc : Classes (-1) x 34 2 17) :
    ∃ u, Split (-1) u ∧ dup (-1) x * dup (-1) u = 136^2 := by
  obtain ⟨p,q,r,hp,hq,hr⟩ := hc
  let c : ℚ := 136
  let s : ℚ := 25
  have htc : x-c≠0 := sub_ne_zero.mpr hn
  let k := (y-s*x)/(x-c)
  have hyLine : y=(s+k)*x-c*k := by dsimp only [k]; field_simp; ring
  have hcurve : y^2=x*((x-c)^2+s^2*x) := by dsimp [c,s]; unfold Curve at hy; linear_combination hy
  have hrel : (x-c)*k^2+2*s*x*k=x*(x-c) := by
    apply (mul_right_inj' htc).mp
    rw [hyLine] at hcurve
    linear_combination hcurve
  let u := k^2+2*s*k+c-x
  let w := (s+k)*u-c*k
  have hsum : x+u=k^2+2*s*k+c := by dsimp only [u]; ring
  have hprod : x*u=c*k^2 := by dsimp only [u]; linear_combination hrel
  have fac (z : ℚ) : z*((z-c)^2+s^2*z)-((s+k)*z-c*k)^2=(z-c)*(z^2-(x+u)*z+x*u) := by
    rw [hsum,hprod]; ring
  have hwCurve : w^2=u*((u-c)^2+s^2*u) := by dsimp only [w]; linear_combination -fac u
  have hpnt : Curve (-1) u w := by unfold Curve; dsimp [c,s] at hwCurve; linear_combination hwCurve
  have hlineprod : y*w= -c*s*k*(k^2+s*k+c) := by
    rw [hyLine]
    dsimp only [w]
    calc
      _ = (s+k)^2*(x*u)-c*k*(s+k)*(x+u)+(c*k)^2 := by ring
      _ = _ := by rw [hsum,hprod]; ring
  have disc : (x^2-c^2)*(u^2-c^2)=4*c*y*w := by
    calc
      _ = (x*u+c^2)^2-c^2*(x+u)^2 := by ring
      _ = 4*c*(y*w) := by rw [hlineprod,hsum,hprod]; ring
      _ = _ := by ring
  have wn : w≠0 := by
    intro h
    have n : x^2-c^2≠0 := by
      rw [show x^2-c^2=(x-c)*(x+c) by ring]
      exact mul_ne_zero htc (add_pos hx.1 (by norm_num [c])).ne'
    have hmul : (x^2-c^2)*(u^2-c^2)=0 := by simpa [h] using disc
    have hu := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left n)
    rcases eq_or_eq_neg_of_sq_eq_sq u c hu with hu|hu <;> norm_num [h,hu,c,s] at hwCurve
  have prodroot (e : ℚ) (he : e*((e-c)^2+s^2*e)=0) :
      (c-e)*(x-e)*(u-e)=((s+k)*e-c*k)^2 := by
    have H := fac e
    rw [he] at H
    linear_combination H
  have hsplit : Split (-1) u := by
    apply from_sq (hpnt ▸ pow_ne_zero _ wn)
    · have E := prodroot 0 (by ring)
      simp only [sub_zero] at E
      exact square_frac (k:=34) (s:=2) (by norm_num [c]) hp (by norm_num [c]) hx.1.ne' _ E
    · exact square_frac (k:=2) (s:=10) (by norm_num [c]) hq (by norm_num [c]) hx.2.1.ne' _
        (prodroot (64*(-1)) (by norm_num [c,s]))
    · exact square_frac (k:=17) (s:=5) (by norm_num [c]) hr (by norm_num [c]) hx.2.2.ne' _
        (prodroot (289*(-1)) (by norm_num [c,s]))
  refine ⟨u,hsplit,?_⟩
  rw [(dup_sq hy hy0).1,(dup_sq hpnt wn).1,← mul_pow,div_mul_div_comm]
  congr 1
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hy0) (mul_ne_zero (by norm_num) wn))).mpr
  dsimp [c] at disc
  linear_combination disc

theorem predecessor_of_classes (classes : UpperClasses) {d x : ℚ} (hd : Allowed d) (hx : Split d x) :
    ∃ u, Split d u ∧ dup d (dup d u)=dup d x := by
  obtain ⟨u,y,hu,yp,he,eq⟩ := halve_split hx
  rcases classes d u y hd hu he with cl|⟨hd',cl⟩|⟨rfl,cl⟩|⟨rfl,cl⟩
  · obtain ⟨p,q,r,hp,hq,hr⟩ := cl
    simp only [one_mul] at hp hq hr
    exact ⟨u,⟨hu,(isSquare_iff_exists_sq _).mpr ⟨p,hp⟩,(isSquare_iff_exists_sq _).mpr ⟨q,hq⟩,
      (isSquare_iff_exists_sq _).mpr ⟨r,hr⟩⟩,congrArg (dup d) eq⟩
  · have dp : 0<d := by rcases hd' with h|h <;> rw [h] <;> norm_num
    obtain ⟨z,hz,ez⟩ := over_top dp hu cl
    exact ⟨z,hz,congrArg (dup d) (ez.trans eq)⟩
  · obtain ⟨z,hz,ez⟩ := over_zero hu cl
    exact ⟨z,hz,congrArg (dup _) (ez.trans eq)⟩
  · have une : u≠136 := by
      intro H; rw [H,show dup (-1) 136=0 by decide +kernel] at eq
      exact hx.1.1.ne' eq.symm
    obtain ⟨z,hz,ez⟩ := over_four hu une he yp.ne' cl
    rw [eq] at ez
    have e : dup (-1) z=64*(-1)*(289*(-1))/x := by
      apply (eq_div_iff hx.1.1.ne').mpr
      linear_combination ez
    exact ⟨z,hz,by rw [e,inversion (by norm_num) hx.1]⟩

end MagicSquareCircle289Twist
