import MagicSquareResearch.RationalCornerTests

/-! Simultaneous split abscissae for a curve and its negative quadratic twist. -/
namespace MagicSquareTwistPair
open MagicSquareRationalParameters MagicSquareCircleAxis

def mob (p : ℚ) : ℚ := (p+1)/(p-1)
def Regular (p : ℚ) : Prop := p ≠ 0 ∧ p ≠ 1 ∧ p ≠ -1
def Compatible (p t : ℚ) : Prop := IsSquare (1+(p*t)^2) ∧ IsSquare (1+(p/t)^2)

def Split (p sign X : ℚ) : Prop :=
  0 < X ∧ 0 < X+sign ∧ 0 < X+sign*p^4 ∧
  IsSquare X ∧ IsSquare (X+sign) ∧ IsSquare (X+sign*p^4)

private theorem reg_mob {p : ℚ} (h : Regular p) : Regular (mob p) := by
  obtain ⟨pn,po,pm⟩ := h
  have d : p-1 ≠ 0 := sub_ne_zero.mpr po
  unfold Regular mob
  refine ⟨div_ne_zero (by intro e; apply pm; linarith) d,?_,?_⟩
  all_goals intro eq; field_simp [d] at eq
  · linarith
  · apply pn; linarith

private theorem mob_mob {p : ℚ} (h : Regular p) : mob (mob p) = p := by
  have d : p-1 ≠ 0 := sub_ne_zero.mpr h.2.1
  have n : mob p-1 ≠ 0 := sub_ne_zero.mpr (reg_mob h).2.1
  change (mob p+1)/(mob p-1) = p
  apply (div_eq_iff n).mpr
  unfold mob
  field_simp
  ring

private theorem clear_square {a z k : ℚ} (hk : k ≠ 0) (eq : a=z*k^2) :
    IsSquare a ↔ IsSquare z := by
  have sq : IsSquare (k^2) := (isSquare_iff_exists_sq _).mpr ⟨k,rfl⟩
  rw [eq]
  exact ⟨fun h => by simpa [hk] using h.div sq,fun h => h.mul sq⟩

private theorem axis {p t : ℚ} (reg : Regular t) :
    Pair ((p^2+1)*(t^2+1)) ((p^2-1)*(2*t)) ↔ Compatible p (mob t) := by
  have dm : t-1 ≠ 0 := sub_ne_zero.mpr reg.2.1
  have dp : t+1 ≠ 0 := by intro e; apply reg.2.2; linarith
  unfold Pair Compatible
  apply and_congr
  · apply clear_square (k:=t-1) dm
    unfold mob
    field_simp
    ring
  · apply clear_square (k:=t+1) dp
    unfold mob
    field_simp
    ring

private theorem reciprocal {p t : ℚ} (hp : p ≠ 0) (ht : t ≠ 0) :
    Compatible p t ↔ Compatible t p := by
  unfold Compatible
  rw [mul_comm p t]
  apply and_congr_right
  intro _
  apply clear_square (k:=p/t) (div_ne_zero hp ht)
  field_simp
  ring

/-- Twice p(p²+1) is a square only in the exceptional nonzero case p=1. -/
private theorem not_square_product {p : ℚ} (h : Regular p) : ¬IsSquare (2*p*(p^2+1)) := by
  obtain ⟨pn,po,pm⟩ := h
  rintro hs
  obtain ⟨z,eq⟩ := hs.exists_sq
  have pos : 0 < p := by
    by_contra! np
    have neg : 2*p < 0 := by linarith [lt_of_le_of_ne np pn]
    have bad := mul_neg_of_neg_of_pos neg (show 0<p^2+1 by positivity)
    nlinarith only [eq,bad,sq_nonneg z]
  let b := z/(2*p)
  have eb : b^2=(p^2+1)/(2*p) := by
    dsimp [b]
    rw [div_pow,←eq]
    field_simp

  have big : 1 < b^2 := by
    rw [eb,lt_div_iff₀ (by positivity)]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr po)]
  have big4 : (1:ℚ)^4 < b^4 := by nlinarith only [big,sq_nonneg (b^2-1)]
  apply MagicSquareNoncongruentAxis.fourth_power_difference_not_square (by norm_num : (1:ℚ)≠0) big4
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(p^2-1)/(2*p),?_⟩
  rw [show b^4=(b^2)^2 by ring,eb]
  field_simp
  ring

private theorem split_positive {p t : ℚ} (hp : Regular p) (ht : Regular t) (co : Compatible p t) :
    Split p 1 ((p*t)^2) := by
  have q := co.2
  have pn := hp.1
  have tn := ht.1
  have k : (p*t)^2+p^4 = (1+(p/t)^2)*(p*t)^2 := by field_simp
  refine ⟨sq_pos_of_ne_zero (mul_ne_zero pn tn),by positivity,by positivity,IsSquare.sq _,?_,?_⟩
  · simpa [add_comm] using co.1
  · simpa only [one_mul,k] using q.mul (IsSquare.sq (p*t))

/-- The product of the two slope tests already gives a split point on the negative twist. -/
theorem split_negative {p t : ℚ} (hp : Regular p) (ht : Regular t)
    (test : IsSquare ((1+(p*t)^2)*(1+(p/t)^2))) :
    ∃ X : ℚ, Split (mob p) (-1) X := by
  let L := p*(t-1/t)
  let J := p*(t+1/t)
  let K := p^2+1
  let b := 2*p
  let N := (p-1)^2
  have pn := hp.1
  have tn := ht.1
  have nz : N ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hp.2.1)
  have lz : L ≠ 0 := by
    apply mul_ne_zero pn
    intro e
    have a := (eq_div_iff tn).mp (sub_eq_zero.mp e)
    have f : (t-1)*(t+1)=0 := by linear_combination a
    rcases mul_eq_zero.mp f with f | f
    · exact ht.2.1 (by linarith)
    · exact ht.2.2 (by linarith)
  have l1 : L^2+K^2=(1+(p*t)^2)*(1+(p/t)^2) := by dsimp [L,K]; field_simp; ring
  have l2 : L^2+b^2=J^2 := by dsimp [L,J,b]; field_simp; ring
  have negReg : Regular (-p) := ⟨neg_ne_zero.mpr pn,by intro e; apply hp.2.2; linarith,
    by intro e; apply hp.2.1; linarith⟩
  have dm : L^2-K*b ≠ 0 := by
    intro e
    apply not_square_product hp
    exact (isSquare_iff_exists_sq _).mpr ⟨L,by dsimp [K,b] at e; linarith⟩
  have dp : L^2+K*b ≠ 0 := by
    intro e
    apply not_square_product negReg
    exact (isSquare_iff_exists_sq _).mpr ⟨L,by dsimp [K,b] at e; nlinarith only [e]⟩
  let X := ((L^2+K^2)*(L^2+b^2))/(L*N)^2
  have e1 : X-1=((L^2+K*b)/(L*N))^2 := by
    dsimp [X]; field_simp [lz,nz]; dsimp [K,b,N]; ring
  have e4 : X-(mob p)^4=((L^2-K*b)/(L*N))^2 := by
    dsimp [X,mob]
    field_simp [lz,nz,sub_ne_zero.mpr hp.2.1]
    dsimp [K,b,N]; ring
  have pos1 : 0<X-1 := e1.symm ▸ sq_pos_of_ne_zero (div_ne_zero dp (mul_ne_zero lz nz))
  have pos4 : 0<X-(mob p)^4 := e4.symm ▸ sq_pos_of_ne_zero (div_ne_zero dm (mul_ne_zero lz nz))
  have sx : IsSquare X := by
    dsimp only [X]
    rw [l1,l2]
    exact (test.mul (IsSquare.sq J)).div (IsSquare.sq _)
  refine ⟨X,by unfold Split; simp only [neg_one_mul,←sub_eq_add_neg]; exact
    ⟨by linarith,pos1,pos4,sx,(isSquare_iff_exists_sq _).mpr ⟨_,e1⟩,(isSquare_iff_exists_sq _).mpr ⟨_,e4⟩⟩⟩

def Both (p : ℚ) : Prop := (∃ X : ℚ, Split p 1 X) ∧ (∃ X : ℚ, Split p (-1) X)

theorem simultaneous_twists {x y : ℚ}
    (h : Tests ((x^2+1)*(y^2+1)) ((x^2-1)*(2*y)) ((2*x)*(y^2-1))) :
    Both x ∧ Both (mob x) := by
  obtain ⟨ha,hb,_,a,b⟩ := h
  have reg (z w : ℚ) (hn : (z^2-1)*(2*w) ≠ 0) (hm : (2*z)*(w^2-1) ≠ 0) : Regular z := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> norm_num at *
  have rx := reg x y ha hb
  have ry := reg y x (by simpa [mul_comm] using hb) (by simpa [mul_comm] using ha)
  have cx := (axis ry).mp a
  have cy := (axis rx).mp (by simpa [mul_comm] using b)
  have cf := (reciprocal ry.1 (reg_mob rx).1).mp cy
  have eh := split_negative (reg_mob rx) ry (cf.1.mul cf.2)
  rw [mob_mob rx] at eh
  exact ⟨⟨⟨_,split_positive rx (reg_mob ry) cx⟩,eh⟩,
    ⟨⟨_,split_positive (reg_mob rx) ry cf⟩,split_negative rx (reg_mob ry) (cx.1.mul cx.2)⟩⟩

#print axioms split_negative
#print axioms simultaneous_twists
end MagicSquareTwistPair
