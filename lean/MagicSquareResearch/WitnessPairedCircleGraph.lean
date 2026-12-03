
import MagicSquareResearch.WitnessValuePencil

/-! Two independent centered corner circles joined by a fractional-linear graph. -/

namespace MagicSquares.Witness.PairedCircleGraph

def den {R : Type*} [CommRing R] (p q : R) := p^2+q^2

def num {R : Type*} [CommRing R] (p q : R) := 4*p*q*(q^2-p^2)

def off (p q : ℚ) := num p q/(den p q)^2

theorem den_ne {p q : ℚ} (h : p≠0 ∨ q≠0) : den p q≠0 := by
  unfold den
  rcases h with hp | hq
  · linarith [sq_pos_of_ne_zero hp, sq_nonneg q]
  · linarith [sq_pos_of_ne_zero hq, sq_nonneg p]

theorem mobius_point {a b c d p q : ℚ}
    (hd : a*d-b*c ≠ 0) (hp : p≠0 ∨ q≠0) :
    a*p+b*q≠0 ∨ c*p+d*q≠0 := by
  by_contra! h
  have P : (a*d-b*c)*p=0 := by linear_combination d*h.1-b*h.2
  have Q : (a*d-b*c)*q=0 := by linear_combination a*h.2-c*h.1
  rcases hp with hp | hq
  · exact (mul_ne_zero hd hp) P
  · exact (mul_ne_zero hd hq) Q

theorem pair_square (p q : ℚ) (hd : den p q≠0) :
    1+off p q=((q^2-p^2+2*p*q)/den p q)^2 ∧
    1-off p q=((q^2-p^2-2*p*q)/den p q)^2 := by
  have h2 := pow_ne_zero 2 hd
  unfold off
  constructor
  · rw [div_pow]
    apply (eq_div_iff h2).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ h2]
    unfold den num
    ring
  · rw [div_pow]
    apply (eq_div_iff h2).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ h2]
    unfold den num
    ring

def grid (p q r s : ℚ) : Fin 3 → Fin 3 → ℚ :=
  FiveRoot.grid 1 (1+off p q) (1+off r s)

theorem graph_lines (p q r s : ℚ) : FiveRoot.Lines (grid p q r s) 3 := by
  simpa only [grid, mul_one] using FiveRoot.completed_lines 1 (1+off p q) (1+off r s)

def edgeNum {R : Type*} [CommRing R] (p q r s e f : R) :=
  den p q^2*den r s^2+e*num p q*den r s^2+f*num r s*den p q^2

theorem edge_clearing (p q r s e f : ℚ) (hp : den p q≠0) (hr : den r s≠0) :
    (1+e*off p q+f*off r s)*(den p q^2*den r s^2)=edgeNum p q r s e f := by
  have hP : off p q*den p q^2=num p q := div_mul_cancel₀ _ (pow_ne_zero 2 hp)
  have hR : off r s*den r s^2=num r s := div_mul_cancel₀ _ (pow_ne_zero 2 hr)
  calc
    _ = den p q^2*den r s^2+e*(off p q*den p q^2)*den r s^2+
        f*(off r s*den r s^2)*den p q^2 := by ring
    _ = _ := by rw [hP,hR]; rfl

theorem rot_den (a b t : ℚ) : den (a*t+b) (-b*t+a)=(a^2+b^2)*den t 1 := by
  unfold den
  ring

theorem rotation_factors (a b t e f : ℚ) :
    edgeNum t 1 (a*t+b) (-b*t+a) e f =
      den t 1^2*((a^2+b^2)^2*(den t 1^2+e*num t 1)+f*num (a*t+b) (-b*t+a)) := by
  unfold edgeNum
  rw [rot_den]
  ring

private theorem mod3_control : ∀ p q : ZMod 3, num p q=0 ∧
    (p≠0 ∨ q≠0 → den p q^2=1) := by
  decide +kernel

/-- Each edge numerator is 1 modulo 3 after taking primitive pairs. -/
theorem edge_no_zero_mod3 (p q r s e f : ℤ)
    (hp : (p:ZMod 3)≠0 ∨ (q:ZMod 3)≠0)
    (hr : (r:ZMod 3)≠0 ∨ (s:ZMod 3)≠0) :
    edgeNum p q r s e f ≠ 0 := by
  intro H
  have H' := congrArg (fun z : ℤ => (z:ZMod 3)) H
  simp only [edgeNum, den, num, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_zero] at H'
  have P := mod3_control (p:ZMod 3) (q:ZMod 3)
  have R := mod3_control (r:ZMod 3) (s:ZMod 3)
  unfold den num at P R
  rw [P.1,R.1,P.2 hp,R.2 hr] at H'
  norm_num at H'

theorem first_anchor :
    let G := grid 47 1203 1 7
    FiveRoot.Lines G 3 ∧ (∀ i j, 0<G i j) ∧ G.Injective2 ∧
    CommonShift.exactSquares G ![![true,false,true], ![false,true,true], ![true,false,true]] := by
  unfold FiveRoot.Lines Function.Injective2 CommonShift.exactSquares
  decide +kernel


def sampleGraph (t : ℚ) : ℚ := (3865887*t-180405)/(32681625*t-1482419)

theorem sample_incidence :
    sampleGraph (47/1203)=1/7 ∧ sampleGraph (241/3603)=1/9 ∧
    sampleGraph (193/8643)=1/8 ∧
    (3865887 : ℚ)*(-1482419)-(-180405)*32681625≠0 := by
  decide +kernel

def slope (t : ℚ) := 4*(1-6*t^2+t^4)/(1+t^2)^3

theorem stationary_anchor :
    let a : ℚ := 655335237960848861157912
    let b : ℚ := -35656120935795382217339
    let c : ℚ := 5175304183533297313839759
    let d : ℚ := -272563755392584049943248
    let t : ℚ := 47/1203
    let u : ℚ := 1/7
    a*d-b*c≠0 ∧ (a*t+b)/(c*t+d)=u ∧
    (a*(241/3603)+b)/(c*(241/3603)+d)=1/9 ∧
    slope t-slope u*((a*d-b*c)/(c*t+d)^2)=0 := by
  decide +kernel

private def quartic (x : ℚ) : ℚ :=
  196988832043441*x^4+2516465124074952*x^3+1444082681144354*x^2-
    2516465124074952*x+196988832043441

private def squareJet (x : ℚ) : ℚ :=
  (-16179532714758227468156856833*x^2+1032844138858409189603231924712*x-
    594356377054704653519286306917)/9850304623165344990127

private def residual (x : ℚ) : ℚ :=
  (18851753841369082411898402881015754663259875305216559730000*x+
    334145971825357234194572844819726385052623690066526103525000)/
    97028501169152569170303093880002097727476129

theorem control_quartic (x : ℚ) :
    edgeNum x 1 (4234*x+437) (-437*x+4234) (-1) (-1) =
      den x 1^2*quartic x := by
  unfold edgeNum den num quartic
  ring

theorem control_osculation (x : ℚ) :
    quartic x-squareJet x^2=(x-1)^3*residual x := by
  unfold quartic squareJet residual
  ring

def controlT : ℚ := -7714620401177792539265/435241292864124321418

theorem control_root : residual controlT=0 ∧ controlT≠1 := by
  decide +kernel

theorem six_square_control :
    let p : ℚ := -7714620401177792539265
    let q : ℚ := 435241292864124321418
    let G := grid p q (4234*p+437*q) (-437*p+4234*q)
    FiveRoot.Lines G 3 ∧ (∀ i j, 0<G i j) ∧ G.Injective2 ∧
    CommonShift.exactSquares G ![![true,true,true], ![false,true,false], ![true,false,true]] := by
  unfold FiveRoot.Lines Function.Injective2 CommonShift.exactSquares
  decide +kernel

#print axioms sample_incidence
#print axioms stationary_anchor
#print axioms control_quartic
#print axioms control_osculation
#print axioms control_root
#print axioms six_square_control
#print axioms den_ne
#print axioms mobius_point
#print axioms pair_square
#print axioms graph_lines
#print axioms edge_clearing
#print axioms rotation_factors
#print axioms edge_no_zero_mod3
#print axioms first_anchor

end MagicSquares.Witness.PairedCircleGraph
