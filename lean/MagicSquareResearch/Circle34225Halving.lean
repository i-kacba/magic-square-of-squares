import MagicSquareResearch.Secant35Dyadic
import Mathlib.NumberTheory.Padics.RingHoms

/-! Halving on the upper component and rational points above the branch locus. -/
namespace Circle34225.Descent

def Allowed (d : ℚ) : Prop := d = -1 ∨ d = -185
def Upper (d x : ℚ) : Prop := 0 < x ∧ 0 < x-44217*d ∧ 0 < x-43433*d
def Split (d x : ℚ) : Prop :=
  Upper d x ∧ IsSquare x ∧ IsSquare (x-44217*d) ∧ IsSquare (x-43433*d)
def Curve (d x y : ℚ) : Prop := y^2 = x*(x-44217*d)*(x-43433*d)
def dup (d x : ℚ) : ℚ := (x^2-44217*d*(43433*d))^2 / (4*x*(x-44217*d)*(x-43433*d))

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
  have ua : u-44217*d=(q+p)*(q+r) := by dsimp [u]; linear_combination hq-hp
  have ub : u-43433*d=(r+p)*(r+q) := by dsimp [u]; linear_combination hr-hp
  have yp : 0 < y := by dsimp [y,u]; positivity
  have he : Curve d u y := by unfold Curve; rw [ua,ub]; dsimp [u,y]; ring
  have da : p^2-q^2=44217*d := by linarith only [hp,hq]
  have db : p^2-r^2=43433*d := by linarith only [hp,hr]
  have dn : u^2-44217*d*(43433*d)=2*p*y := by
    calc
      _ = u^2-(p^2-q^2)*(p^2-r^2) := by rw [da,db]
      _ = _ := by dsimp [u,y]; ring
  refine ⟨u,y,⟨by dsimp [u]; positivity,by rw [ua]; positivity,by rw [ub]; positivity⟩,yp,he,?_⟩
  have hd : 4*u*(u-44217*d)*(u-43433*d)=4*y^2 := by unfold Curve at he; linear_combination -4*he
  rw [dup,dn,hd,hp]
  field_simp [yp.ne']
  ring

theorem dup_sq {d x y : ℚ} (h : Curve d x y) (hy : y ≠ 0) :
    dup d x = ((x^2-44217*d*(43433*d))/(2*y))^2 ∧
    dup d x-44217*d = (((x-44217*d)^2-34666128*d^2)/(2*y))^2 ∧
    dup d x-43433*d = (((x-43433*d)^2+34051472*d^2)/(2*y))^2 := by
  have he : 4*x*(x-44217*d)*(x-43433*d)=(2*y)^2 := by unfold Curve at h; linear_combination -4*h
  unfold Curve at h
  unfold dup
  rw [he]
  refine ⟨?_,?_,?_⟩ <;> rw [div_pow] <;> field_simp [hy] <;> (try rw [h]) <;> ring

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

private noncomputable def integral (x : ℚ) (h : 0 ≤ v₂ x) : ℤ_[2] :=
  ⟨(x : ℚ_[2]), (Padic.norm_le_one_iff_val_nonneg _).mpr (by rwa [Padic.valuation_ratCast])⟩

private theorem integral_sq {u : ℤ_[2]} {q : ℚ} (e : (u : ℚ_[2]) = (q : ℚ_[2]))
    (h : IsSquare q) : IsSquare u := by
  obtain ⟨r,hr⟩ := h.exists_sq
  have v := PadicInt.valuation_coe_nonneg (x:=u)
  rw [e,Padic.valuation_ratCast,hr,padicValRat.pow] at v
  have vr : 0 ≤ v₂ r := by norm_num at v; omega
  refine (isSquare_iff_exists_sq _).mpr ⟨integral r vr,?_⟩
  apply Subtype.ext
  change (u : ℚ_[2]) = (r : ℚ_[2])^2
  rw [e,hr,Rat.cast_pow]

private theorem mod32 (d : ℤ) (hd : d= -1 ∨ d= -185) :
    ∀ x : ZMod 32, IsSquare x → IsSquare (x-44217*d) → IsSquare (x-43433*d) →
      (x.cast : ZMod 16) = 0 := by
  rcases hd with h|h <;> subst d <;> unfold IsSquare <;> decide +kernel

theorem integral_split_gap {d x : ℚ} (hd : Allowed d) (hs : Split d x) (hi : 0 ≤ v₂ x) :
    4 ≤ v₂ x := by
  obtain ⟨D,hdD,rfl⟩ : ∃ D : ℤ, (D= -1 ∨ D= -185) ∧ d=(D:ℚ) := by
    rcases hd with H|H <;> [use -1; use -185] <;> norm_num [H]
  let X := integral x hi
  let f := PadicInt.toZModPow (p:=2) 5
  have q0 : IsSquare X := integral_sq rfl hs.2.1
  have qa : IsSquare (X-44217*(D:ℤ_[2])) := integral_sq (q := x-44217*D) (by push_cast [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_intCast]; rfl) hs.2.2.1
  have qb : IsSquare (X-43433*(D:ℤ_[2])) := integral_sq (q := x-43433*D) (by push_cast [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_intCast]; rfl) hs.2.2.2
  have qa' : IsSquare (f X-44217*(D:ZMod 32)) := by simpa only [map_sub,map_mul,map_ofNat,map_intCast] using qa.map f
  have qb' : IsSquare (f X-43433*(D:ZMod 32)) := by simpa only [map_sub,map_mul,map_ofNat,map_intCast] using qb.map f
  have H := mod32 D hdD (f X) (q0.map f) qa' qb'
  have nz : X ≠ 0 := by
    intro e
    have e' := congrArg (fun z : ℤ_[2] => (z:ℚ_[2])) e
    have r : x=0 := by exact_mod_cast (show (x:ℚ_[2])=0 from e')
    exact hs.1.1.ne' r
  have val : (X.valuation : ℤ) = v₂ x :=
    (PadicInt.valuation_coe X).symm.trans (Padic.valuation_ratCast _)
  have cond (n : ℕ) : PadicInt.toZModPow n X = 0 ↔ n ≤ X.valuation := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.mem_span_pow_iff_le_valuation _ nz]
  have hh := (cond 4).mp ((PadicInt.cast_toZModPow 4 5 (by decide) X).symm.trans H)
  omega

private theorem constants {d : ℚ} (hd : Allowed d) :
    v₂ (44217*d)=0 ∧ v₂ (43433*d)=0 ∧ v₂ (44217*d*(43433*d))=0 ∧
    44217*d ≠ 0 ∧ 43433*d ≠ 0 ∧ 44217*d*(43433*d) ≠ 0 := by
  rcases hd with h|h <;> subst d <;> decide +kernel

private theorem val_dup {d x : ℚ} (hx : x≠0) (ha : x-44217*d≠0) (hb : x-43433*d≠0)
    (hn : x^2-44217*d*(43433*d)≠0) :
    v₂ (dup d x) = 2*v₂ (x^2-44217*d*(43433*d)) - (2+v₂ x+v₂ (x-44217*d)+v₂ (x-43433*d)) := by
  have h4 : v₂ 4 = 2 := by decide +kernel
  rw [dup,padicValRat.div (pow_ne_zero _ hn) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) ha) hb),
    padicValRat.pow,padicValRat.mul (mul_ne_zero (mul_ne_zero (by norm_num) hx) ha) hb,
    padicValRat.mul (mul_ne_zero (by norm_num) hx) ha,padicValRat.mul (by norm_num) hx,h4]
  norm_num

private theorem sub_val {x y : ℚ} (hx : x≠0) (hy : y≠0) (lt : v₂ x < v₂ y) :
    x-y≠0 ∧ v₂ (x-y)=v₂ x := by
  have hn : x-y≠0 := fun h => (ne_of_lt lt) (congrArg _ (sub_eq_zero.mp h))
  exact ⟨hn,MagicSquareSecant35.v_sub_lt hn hx hy lt⟩

theorem negative_dup {d x : ℚ} (hd : Allowed d) (hv : v₂ x<0) :
    v₂ (dup d x)=v₂ x-2 := by
  obtain ⟨va,vb,vc,na,nb,nc⟩ := constants hd
  have hx : x≠0 := by rintro rfl; simp at hv
  obtain ⟨ha,wa⟩ := sub_val hx na (by omega)
  obtain ⟨hb,wb⟩ := sub_val hx nb (by omega)
  have vp : v₂ (x^2)=2*v₂ x := by simp [padicValRat.pow]
  obtain ⟨hn,wn⟩ := sub_val (pow_ne_zero 2 hx) nc (by omega)
  rw [val_dup hx ha hb hn,wa,wb,wn,vp]
  omega

theorem split_dup_negative {d x : ℚ} (hd : Allowed d) (h : Split d x) : v₂ (dup d x)<0 := by
  by_cases hv : v₂ x < 0
  · rw [negative_dup hd hv]; omega
  obtain ⟨va,vb,vc,na,nb,nc⟩ := constants hd
  obtain ⟨xp,ap,bp⟩ := h.1
  have vp : v₂ (x^2)=2*v₂ x := by simp [padicValRat.pow]
  have low {t : ℚ} (nt : x-t≠0) : min (v₂ x) (v₂ t) ≤ v₂ (x-t) := by
    simpa [sub_eq_add_neg] using padicValRat.min_le_padicValRat_add (p:=2)
      (show x + -t ≠ 0 by simpa [sub_eq_add_neg] using nt)
  have hz := integral_split_gap hd h (by omega)
  obtain ⟨hn,wn⟩ := sub_val nc (pow_ne_zero 2 xp.ne') (by omega)
  have neg : x^2-44217*d*(43433*d) = -(44217*d*(43433*d)-x^2) := by ring
  rw [val_dup xp.ne' ap.ne' bp.ne' (neg ▸ neg_ne_zero.mpr hn),neg,padicValRat.neg,wn]
  have := low ap.ne'
  have := low bp.ne'
  omega

/-- A split predecessor with the same fourth multiple strictly lowers dyadic depth. -/
theorem no_split_of_predecessor {d : ℚ} (hd : Allowed d)
    (half : ∀ x, Split d x → ∃ s, Split d s ∧ dup d (dup d s) = dup d x) :
    ∀ x, ¬ Split d x := by
  intro x hx
  let depth (x : ℚ) := (-v₂ (dup d x)).toNat
  let P (n : ℕ) := ∃ x, Split d x ∧ depth x=n
  have hP : ∃ n, P n := ⟨_,x,hx,rfl⟩
  classical
  obtain ⟨u,hu,eq⟩ := Nat.find_spec hP
  obtain ⟨s,hs,hsu⟩ := half u hu
  have hn := split_dup_negative hd hs
  have hh := negative_dup hd hn
  rw [hsu] at hh
  have hm := Nat.find_min' hP (show P (depth s) from ⟨s,hs,rfl⟩)
  dsimp [depth] at eq hm
  omega

end Circle34225.Descent
