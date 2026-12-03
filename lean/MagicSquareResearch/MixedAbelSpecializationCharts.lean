import MagicSquareResearch.MixedAbelSpecializationCurve
import MagicSquareResearch.MixedChabautyDisk

/-! Explicit reductions of the affine ideals occurring in the Abel relation. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedCantorLog
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
private abbrev inc : O →+* K := PadicInt.Coe.ringHom

def chartIdeal {R : Type*} [CommRing R] (u v : R[X]) : Ideal (Coordinate R) :=
  Ideal.span {base u,Y-base v}

def pointIdeal {R : Type*} [CommRing R] (x y : R) : Ideal (Coordinate R) :=
  chartIdeal (X-C x) (C y)

theorem map_chartIdeal {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (u v : R[X]) :
    (chartIdeal u v).map (coefficientMap f) = chartIdeal (u.map f) (v.map f) := by
  simp only [chartIdeal,Ideal.map_span,Set.image_pair,
    coefficientMap_base,coefficientMap_Y,map_sub]

theorem map_pointIdeal {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (x y : R) :
    (pointIdeal x y).map (coefficientMap f) = pointIdeal (f x) (f y) := by
  simp [pointIdeal,map_chartIdeal]

theorem map_poly {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (s : List R) : (poly s).map f = poly (s.map f) := by
  induction s with
  | nil => simp [poly]
  | cons a s ih => simp [poly,ih]

def liftedChart {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂) : Ideal Integral :=
  chartIdeal (poly [P.a,P.b,1]) (poly [P.c,P.d])

theorem liftedChart_generic {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂) :
    (liftedChart P).map (coefficientMap inc) =
      chartIdeal (A.u.map (Rat.castHom K)) (A.v.map (Rat.castHom K)) := by
  rw [P.u_chart,P.v_chart]
  simp [liftedChart,map_chartIdeal,map_poly]
  rfl

private theorem coefficients_u :
    ∀ a b : ZMod 7, 4^2+b*4+a=0 → 2^2+b*2+a=0 → a=1 ∧ b=1 := by decide +kernel

private theorem coefficients_v :
    ∀ c d : ZMod 7, d*4+c=2 → d*2+c=0 → c=5 ∧ d=1 := by decide +kernel

private theorem reduction_of_liftedChart {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂)
    (xOrd : (ZMod.cast x₄ : ZMod 7)=4) (yOrd : (ZMod.cast y₄ : ZMod 7)=2)
    (xBranch : (ZMod.cast x₂ : ZMod 7)=2) (yBranch : (ZMod.cast y₂ : ZMod 7)=0) :
    (liftedChart P).map reduction =
      chartIdeal (poly ([1,1,1] : List (ZMod 7))) (poly [5,1]) := by
  have xO : residue7 P.xOrd = 4 := by rw [←residue_compatible,P.xOrd_residue,xOrd]
  have xB : residue7 P.xBranch = 2 := by rw [←residue_compatible,P.xBranch_residue,xBranch]
  have yO : residue7 P.d*4+residue7 P.c = 2 := by
    rw [←xO,←map_mul,←map_add,←residue_compatible,P.yOrd_residue,yOrd]
  have yB : residue7 P.d*2+residue7 P.c = 0 := by
    rw [←xB,←map_mul,←map_add,←residue_compatible,P.yBranch_residue,yBranch]
  obtain ⟨ha,hb⟩ := coefficients_u (residue7 P.a) (residue7 P.b)
    (by simpa only [map_add,map_mul,map_pow,map_zero,xO] using congrArg residue7 P.rootOrd)
    (by simpa only [map_add,map_mul,map_pow,map_zero,xB] using congrArg residue7 P.rootBranch)
  obtain ⟨hc,hd⟩ := coefficients_v (residue7 P.c) (residue7 P.d) yO yB
  simp [liftedChart,reduction,map_chartIdeal,map_poly,ha,hb,hc,hd]

/-- The two actual lifted endpoints of the anchor have the same ideal on
the special affine curve. -/
theorem anchor_same_reduction (P : LocalPair seed 32 16 23 14)
    (Q : LocalPair eleven 39 44 23 7) :
    (liftedChart Q).map reduction = (liftedChart P).map reduction := by
  rw [reduction_of_liftedChart Q (by decide) (by decide) (by decide) (by decide),
      reduction_of_liftedChart P (by decide) (by decide) (by decide) (by decide)]

private theorem small_abscissa {x : ℚ} (h : 7∣x.num.natAbs) : ‖(x : K)‖ < 1 := by
  have hd : ¬7∣x.den := by
    intro hd
    have H := Nat.dvd_gcd h hd
    rw [x.reduced.gcd_eq_one] at H
    exact (by decide : ¬7∣1) H
  have D : ‖(x.den : K)‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hd)
  have N : ‖(x.num : K)‖ < 1 := Padic.norm_intCast_lt_one_iff.mpr (Int.natCast_dvd.mpr h)
  rw [←x.num_div_den]
  push_cast
  rwa [norm_div,D,div_one]

/-- An affine point in the zero disk has an integral ideal lifting the
point and reducing to the branch ideal at `(0,0)`. -/
theorem zero_disk_specialization {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (hx : 7∣x.num.natAbs) :
    ∃ a b : O, inc a = (x : K) ∧ inc b = (y : K) ∧
      (pointIdeal a b).map reduction = pointIdeal (0 : ZMod 7) 0 := by
  have xs := small_abscissa hx
  have ys : ‖(y : K)‖ < 1 :=
    (MixedChabautyDisk.affine_parameter h hx).1.trans_lt (by norm_num)
  let a : O := ⟨(x : K),xs.le⟩
  let b : O := ⟨(y : K),ys.le⟩
  have za : residue7 a=0 := (residue_eq_zero_iff_small a).mpr xs
  have zb : residue7 b=0 := (residue_eq_zero_iff_small b).mpr ys
  exact ⟨a,b,rfl,rfl,by rw [reduction,map_pointIdeal,za,zb]⟩

private theorem small_inverse {x : ℚ} (h : 7∣x.den) : ‖(x : K)⁻¹‖ < 1 := by
  have hn : ¬7∣x.num.natAbs := by
    intro hn
    have H := Nat.dvd_gcd hn h
    rw [x.reduced.gcd_eq_one] at H
    exact (by decide : ¬7∣1) H
  have N : ‖(x.num : K)‖ = 1 := le_antisymm (Padic.norm_int_le_one _) (le_of_not_gt
    (fun z => hn (Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp z))))
  have D : ‖(x.den : K)‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr h
  rw [←x.num_div_den]
  push_cast
  rwa [inv_div,norm_div,N,div_one]

/-- The contraction of a point with nonintegral abscissa has empty support
on the special affine chart. The contracted ideal contains `1-X/x`,
whose reduction is one. -/
theorem infinity_disk_specialization {x : ℚ} (y : K) (hx : 7∣x.den) :
    (((pointIdeal (x : K) y).comap (coefficientMap inc)).map reduction) = ⊤ := by
  have x0 : x ≠ 0 := by
    intro E
    subst x
    simp at hx
  have xn : (x : K) ≠ 0 := by exact_mod_cast x0
  have small := small_inverse hx
  let r : O := ⟨(x : K)⁻¹,small.le⟩
  have rr : residue7 r = 0 := (residue_eq_zero_iff_small r).mpr small
  let w : Integral := base (1-C r*X)
  have redw : reduction w = 1 := by
    simp [reduction,w,rr]
  have mw : w ∈ (pointIdeal (x : K) y).comap (coefficientMap inc) := by
    change coefficientMap inc w ∈ pointIdeal (x : K) y
    have E : 1-C ((x : K)⁻¹)*X = -C ((x : K)⁻¹)*(X-C (x : K)) := by
      calc
        _ = C ((x : K)⁻¹)*C (x : K)-C ((x : K)⁻¹)*X := by
          rw [←map_mul,inv_mul_cancel₀ xn,map_one]
        _ = _ := by ring
    have M : base (X-C (x : K)) ∈ pointIdeal (x : K) y :=
      Ideal.subset_span (by simp)
    change coefficientMap inc (base (1-C r*X)) ∈ pointIdeal (x : K) y
    rw [coefficientMap_base,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,map_C,map_X]
    change base (1-C ((x : K)⁻¹)*X) ∈ pointIdeal (x : K) y
    rw [E,map_mul]
    exact (pointIdeal (x : K) y).mul_mem_left _ M
  apply (Ideal.eq_top_iff_one _).mpr
  rw [←redw]
  exact Ideal.mem_map_of_mem reduction mw

#print axioms liftedChart_generic
#print axioms anchor_same_reduction
#print axioms zero_disk_specialization
#print axioms infinity_disk_specialization

end
end MagicSquareCenter.MixedAbelSpecialization

