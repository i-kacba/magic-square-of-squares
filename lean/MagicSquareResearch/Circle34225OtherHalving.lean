import MagicSquareResearch.Secant35Dyadic
import Mathlib.NumberTheory.Padics.RingHoms

/-! Terminating rational halving on the two elliptic curves for the other mark. -/
namespace Circle34225Other.Descent

def A (d : Bool) : ℤ := if d then -20944 else -8335360
def B (d : Bool) : ℤ := if d then -27727 else -7947415
def Upper (d : Bool) (x : ℚ) : Prop := 0 < x ∧ 0 < x-(A d:ℚ) ∧ 0 < x-(B d:ℚ)
def Split (d : Bool) (x : ℚ) : Prop :=
  Upper d x ∧ IsSquare x ∧ IsSquare (x-(A d:ℚ)) ∧ IsSquare (x-(B d:ℚ))
def Curve (d : Bool) (x y : ℚ) : Prop := y^2 = x*(x-(A d:ℚ))*(x-(B d:ℚ))
def dup (d : Bool) (x : ℚ) : ℚ := (x^2-(A d:ℚ)*((B d:ℚ)))^2 / (4*x*(x-(A d:ℚ))*(x-(B d:ℚ)))

private theorem pos_root {x : ℚ} (hp : 0 < x) (h : IsSquare x) :
    ∃ p : ℚ, 0 < p ∧ x=p^2 := by
  obtain ⟨r,hr⟩ := h.exists_sq
  exact ⟨|r|,abs_pos.mpr (fun e => hp.ne' (by simp [hr,e])),by rwa [sq_abs]⟩

theorem halve_split {d : Bool} {x : ℚ} (hx : Split d x) :
    ∃ u y : ℚ, Upper d u ∧ 0 < y ∧ Curve d u y ∧ dup d u = x := by
  obtain ⟨⟨xp,xa,xb⟩,sx,sa,sb⟩ := hx
  obtain ⟨p,pp,hp⟩ := pos_root xp sx
  obtain ⟨q,pq,hq⟩ := pos_root xa sa
  obtain ⟨r,pr,hr⟩ := pos_root xb sb
  let u := (p+q)*(p+r)
  let y := u*(q+r)
  have ua : u-(A d:ℚ)=(q+p)*(q+r) := by dsimp [u]; linear_combination hq-hp
  have ub : u-(B d:ℚ)=(r+p)*(r+q) := by dsimp [u]; linear_combination hr-hp
  have yp : 0 < y := by dsimp [y,u]; positivity
  have he : Curve d u y := by unfold Curve; rw [ua,ub]; dsimp [u,y]; ring
  have da : p^2-q^2=(A d:ℚ) := by linarith only [hp,hq]
  have db : p^2-r^2=(B d:ℚ) := by linarith only [hp,hr]
  have dn : u^2-(A d:ℚ)*((B d:ℚ))=2*p*y := by
    calc
      _ = u^2-(p^2-q^2)*(p^2-r^2) := by rw [da,db]
      _ = _ := by dsimp [u,y]; ring
  refine ⟨u,y,⟨by dsimp [u]; positivity,by rw [ua]; positivity,by rw [ub]; positivity⟩,yp,he,?_⟩
  have hd : 4*u*(u-(A d:ℚ))*(u-(B d:ℚ))=4*y^2 := by unfold Curve at he; linear_combination -4*he
  rw [dup,dn,hd,hp]
  field_simp [yp.ne']
  ring

theorem dup_sq {d : Bool} {x y : ℚ} (h : Curve d x y) (hy : y ≠ 0) :
    dup d x = ((x^2-(A d:ℚ)*((B d:ℚ)))/(2*y))^2 ∧
    dup d x-(A d:ℚ) = (((x-(A d:ℚ))^2-((A d:ℚ)*((A d:ℚ)-B d)))/(2*y))^2 ∧
    dup d x-(B d:ℚ) = (((x-(B d:ℚ))^2-((B d:ℚ)*((B d:ℚ)-A d)))/(2*y))^2 := by
  have he : 4*x*(x-(A d:ℚ))*(x-(B d:ℚ))=(2*y)^2 := by unfold Curve at h; linear_combination -4*h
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


theorem integral_split_unit {d : Bool} {x : ℚ} (hs : Split d x) (hi : 0 ≤ v₂ x) : v₂ x=0 := by
  let X := integral x hi
  let f := PadicInt.toZModPow (p:=2) 2
  have q0 : IsSquare X := integral_sq rfl hs.2.1
  have qb : IsSquare (X-(B d:ℤ_[2])) := integral_sq (q := x-B d)
      (by push_cast [PadicInt.coe_sub,PadicInt.coe_intCast]; rfl) hs.2.2.2
  have qb' : IsSquare (f X-(B d:ZMod 4)) := by simpa only [map_sub,map_intCast] using qb.map f
  have tab : ∀ i : Bool, ∀ t : ZMod 4, IsSquare t → IsSquare (t-B i) → (t.cast:ZMod 2)≠0 := by decide +kernel
  have H := tab d (f X) (q0.map f) qb'
  have nz : X ≠ 0 := by
    intro e
    have e' := congrArg (fun z : ℤ_[2] => (z:ℚ_[2])) e
    have r : x=0 := by exact_mod_cast (show (x:ℚ_[2])=0 from e')
    exact hs.1.1.ne' r
  have val : (X.valuation : ℤ) = v₂ x :=
    (PadicInt.valuation_coe X).symm.trans (Padic.valuation_ratCast _)
  have cond : PadicInt.toZModPow 1 X = 0 ↔ 1 ≤ X.valuation := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.mem_span_pow_iff_le_valuation _ nz]
  have hn : ¬1≤X.valuation := by
    intro hh; exact H ((PadicInt.cast_toZModPow 1 2 (by decide) X).trans (cond.mpr hh))
  omega

private theorem constants (d : Bool) :
    0 < v₂ (A d:ℚ) ∧ v₂ (B d:ℚ)=0 ∧ 0 < v₂ ((A d:ℚ)*(B d:ℚ)) ∧
    (A d:ℚ)≠0 ∧ (B d:ℚ)≠0 ∧ (A d:ℚ)*(B d:ℚ)≠0 := by
  cases d <;> decide +kernel

private theorem val_dup {d : Bool} {x : ℚ} (hx : x≠0) (ha : x-(A d:ℚ)≠0) (hb : x-(B d:ℚ)≠0)
    (hn : x^2-(A d:ℚ)*((B d:ℚ))≠0) :
    v₂ (dup d x) = 2*v₂ (x^2-(A d:ℚ)*((B d:ℚ))) - (2+v₂ x+v₂ (x-(A d:ℚ))+v₂ (x-(B d:ℚ))) := by
  have h4 : v₂ 4 = 2 := by decide +kernel
  rw [dup,padicValRat.div (pow_ne_zero _ hn) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) ha) hb),
    padicValRat.pow,padicValRat.mul (mul_ne_zero (mul_ne_zero (by norm_num) hx) ha) hb,
    padicValRat.mul (mul_ne_zero (by norm_num) hx) ha,padicValRat.mul (by norm_num) hx,h4]
  norm_num

private theorem sub_val {x y : ℚ} (hx : x≠0) (hy : y≠0) (lt : v₂ x < v₂ y) :
    x-y≠0 ∧ v₂ (x-y)=v₂ x := by
  have hn : x-y≠0 := fun h => (ne_of_lt lt) (congrArg _ (sub_eq_zero.mp h))
  exact ⟨hn,MagicSquareSecant35.v_sub_lt hn hx hy lt⟩

theorem negative_dup {d : Bool} {x : ℚ} (hv : v₂ x<0) :
    v₂ (dup d x)=v₂ x-2 := by
  obtain ⟨va,vb,vc,na,nb,nc⟩ := constants d
  have hx : x≠0 := by rintro rfl; simp at hv
  obtain ⟨ha,wa⟩ := sub_val hx na (by omega)
  obtain ⟨hb,wb⟩ := sub_val hx nb (by omega)
  have vp : v₂ (x^2)=2*v₂ x := by simp [padicValRat.pow]
  obtain ⟨hn,wn⟩ := sub_val (pow_ne_zero 2 hx) nc (by omega)
  rw [val_dup hx ha hb hn,wa,wb,wn,vp]
  omega

theorem split_dup_negative {d : Bool} {x : ℚ} (h : Split d x) : v₂ (dup d x)<0 := by
  by_cases hv : v₂ x < 0
  · rw [negative_dup (d:=d) hv]; omega
  obtain ⟨va,vb,vc,na,nb,nc⟩ := constants d
  obtain ⟨xp,ap,bp⟩ := h.1
  have vp : v₂ (x^2)=2*v₂ x := by simp [padicValRat.pow]
  have low {t : ℚ} (nt : x-t≠0) : min (v₂ x) (v₂ t) ≤ v₂ (x-t) := by
    simpa [sub_eq_add_neg] using padicValRat.min_le_padicValRat_add (p:=2)
      (show x + -t ≠ 0 by simpa [sub_eq_add_neg] using nt)
  have hz := integral_split_unit h (by omega)
  obtain ⟨hn,wn⟩ := sub_val (pow_ne_zero 2 xp.ne') nc (by omega)
  rw [val_dup xp.ne' ap.ne' bp.ne' hn,wn,vp]
  have := low ap.ne'
  have := low bp.ne'
  omega

/-- A split predecessor with the same fourth multiple strictly lowers dyadic depth. -/
theorem no_split_of_predecessor {d : Bool}
    (half : ∀ x, Split d x → ∃ s, Split d s ∧ dup d (dup d s) = dup d x) :
    ∀ x, ¬ Split d x := by
  intro x hx
  let depth (x : ℚ) := (-v₂ (dup d x)).toNat
  let P (n : ℕ) := ∃ x, Split d x ∧ depth x=n
  have hP : ∃ n, P n := ⟨_,x,hx,rfl⟩
  classical
  obtain ⟨u,hu,eq⟩ := Nat.find_spec hP
  obtain ⟨s,hs,hsu⟩ := half u hu
  have hn := split_dup_negative (d:=d) hs
  have hh := negative_dup (d:=d) hn
  rw [hsu] at hh
  have hm := Nat.find_min' hP (show P (depth s) from ⟨s,hs,rfl⟩)
  dsimp [depth] at eq hm
  omega

end Circle34225Other.Descent
