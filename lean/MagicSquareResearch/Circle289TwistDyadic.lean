import MagicSquareResearch.Circle289TwistBase
import Mathlib.NumberTheory.Padics.RingHoms

/-! The 2-adic valuation of a doubled split abscissa supplies a strict descent. -/
namespace MagicSquareCircle289Twist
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

private theorem mod128 (d : ℤ) (hd : d= -1 ∨ d=119 ∨ d=161 ∨ d= -391) :
    ∀ x : ZMod 128, IsSquare x → IsSquare (x-64*d) → IsSquare (x-289*d) →
      (x.cast : ZMod 2) ≠ 0 ∨ (x.cast : ZMod 64) = 0 := by
  rcases hd with h|h|h|h <;> subst d <;> unfold IsSquare <;> decide +kernel

theorem integral_split_gap {d x : ℚ} (hd : Allowed d) (hs : Split d x) (hi : 0 ≤ v₂ x) :
    v₂ x = 0 ∨ 6 ≤ v₂ x := by
  obtain ⟨D,hdD,rfl⟩ : ∃ D : ℤ, (D= -1 ∨ D=119 ∨ D=161 ∨ D= -391) ∧ d=(D:ℚ) := by
    rcases hd with H|H|H|H <;> [use -1; use 119; use 161; use -391] <;> norm_num [H]
  let X := integral x hi
  let f := PadicInt.toZModPow (p:=2) 7
  have q0 : IsSquare X := integral_sq rfl hs.2.1
  have qa : IsSquare (X-64*(D:ℤ_[2])) := integral_sq (q := x-64*D) (by push_cast [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_intCast]; rfl) hs.2.2.1
  have qb : IsSquare (X-289*(D:ℤ_[2])) := integral_sq (q := x-289*D) (by push_cast [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_intCast]; rfl) hs.2.2.2
  have qa' : IsSquare (f X-64*(D:ZMod 128)) := by simpa only [map_sub,map_mul,map_ofNat,map_intCast] using qa.map f
  have qb' : IsSquare (f X-289*(D:ZMod 128)) := by simpa only [map_sub,map_mul,map_ofNat,map_intCast] using qb.map f
  have H := mod128 D hdD (f X) (q0.map f) qa' qb'
  have nz : X ≠ 0 := by
    intro e
    have e' := congrArg (fun z : ℤ_[2] => (z:ℚ_[2])) e
    have r : x=0 := by exact_mod_cast (show (x:ℚ_[2])=0 from e')
    exact hs.1.1.ne' r
  have val : (X.valuation : ℤ) = v₂ x :=
    (PadicInt.valuation_coe X).symm.trans (Padic.valuation_ratCast _)
  have cond (n : ℕ) : PadicInt.toZModPow n X = 0 ↔ n ≤ X.valuation := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.mem_span_pow_iff_le_valuation _ nz]
  rcases H with H|H
  · have hh : ¬ 1 ≤ X.valuation := by
      intro hh
      apply H
      exact (PadicInt.cast_toZModPow 1 7 (by decide) X).trans ((cond 1).mpr hh)
    left; omega
  · have hh := (cond 6).mp ((PadicInt.cast_toZModPow 6 7 (by decide) X).symm.trans H)
    right; omega

private theorem constants {d : ℚ} (hd : Allowed d) :
    v₂ (64*d)=6 ∧ v₂ (289*d)=0 ∧ v₂ (64*d*(289*d))=6 ∧
    64*d ≠ 0 ∧ 289*d ≠ 0 ∧ 64*d*(289*d) ≠ 0 := by
  rcases hd with h|h|h|h <;> subst d <;> decide +kernel

private theorem val_dup {d x : ℚ} (hx : x≠0) (ha : x-64*d≠0) (hb : x-289*d≠0)
    (hn : x^2-64*d*(289*d)≠0) :
    v₂ (dup d x) = 2*v₂ (x^2-64*d*(289*d)) - (2+v₂ x+v₂ (x-64*d)+v₂ (x-289*d)) := by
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
  rcases integral_split_gap hd h (by omega) with hz|hz
  · obtain ⟨hn,wn⟩ := sub_val (pow_ne_zero 2 xp.ne') nc (by omega)
    rw [val_dup xp.ne' ap.ne' bp.ne' hn,wn,vp]
    have := low ap.ne'
    have := low bp.ne'
    omega
  · obtain ⟨hn,wn⟩ := sub_val nc (pow_ne_zero 2 xp.ne') (by omega)
    have neg : x^2-64*d*(289*d) = -(64*d*(289*d)-x^2) := by ring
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

end MagicSquareCircle289Twist
