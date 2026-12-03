import MagicSquareResearch.MixedAbelRelation

/-! Clearing the signed exponents and the denominator in the actual
principal relation on the rational affine chart. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open MixedCantorLog MixedCantorGeometry MixedAbelRelation
open scoped nonZeroDivisors
noncomputable section

private theorem split_power {G : Type*} [CommGroup G] (x y : G) (n : ℤ) :
    (x/y)^n = (x^n.toNat*y^(-n).toNat)/(y^n.toNat*x^(-n).toNat) := by
  have E : n = (n.toNat : ℤ)-((-n).toNat : ℤ) := by omega
  calc
    (x/y)^n = (x/y)^((n.toNat : ℤ)-((-n).toNat : ℤ)) := congrArg (fun k : ℤ => (x/y)^k) E
    _ = _ := by
      rw [zpow_sub,zpow_natCast,zpow_natCast,←div_eq_mul_inv,div_pow,div_pow,
        div_div_eq_mul_div,div_mul_eq_mul_div,div_div]

private theorem clear_signed {G : Type*} [CommGroup G] (E S P C f : G) (m n : ℤ)
    (h : (E/S)^n*f = (P/C)^m) :
    f*((E^n.toNat*S^(-n).toNat)*(C^m.toNat*P^(-m).toNat)) =
      (S^n.toNat*E^(-n).toNat)*(P^m.toNat*C^(-m).toNat) := by
  rw [split_power E S n,split_power P C m] at h
  let a := E^n.toNat*S^(-n).toNat
  let b := S^n.toNat*E^(-n).toNat
  let c := P^m.toNat*C^(-m).toNat
  let d := C^m.toNat*P^(-m).toNat
  change (a/b)*f=c/d at h
  change f*(a*d)=b*c
  calc
    _ = ((a/b)*f)*(b*d) := by
      calc
        _ = ((a/b)*b)*f*d := by rw [div_mul_cancel]; ac_rfl
        _ = _ := by ac_rfl
    _ = (c/d)*(b*d) := by rw [h]
    _ = ((c/d)*d)*b := by ac_rfl
    _ = _ := by rw [div_mul_cancel,mul_comm]

/-- On the affine chart the chosen center is the branch ideal or the top
ideal, according to which disk is used. -/
def rationalCenterIdeal (atZero : Bool) : Ideal Affine :=
  if atZero then mumford branch else ⊤

/-- The two products of integral divisor ideals after clearing signed
exponents in the relation. -/
def rationalLeft (x y : ℚ) (atZero : Bool) (m n : ℤ) : Ideal Affine :=
  ((mumford eleven)^n.toNat * (mumford seed)^(-n).toNat) *
    ((rationalCenterIdeal atZero)^m.toNat * (mumford (pointChart x y))^(-m).toNat)

def rationalRight (x y : ℚ) (atZero : Bool) (m n : ℤ) : Ideal Affine :=
  ((mumford seed)^n.toNat * (mumford eleven)^(-n).toNat) *
    ((mumford (pointChart x y))^m.toNat * (rationalCenterIdeal atZero)^(-m).toNat)

private abbrev FI := FractionalIdeal Affine⁰ (FractionRing Affine)

private theorem chart_val (A : Chart) (h : Valid A) :
    (chartIdeal A h : FI) = (mumford A : FI) :=
  (MixedMumfordNormal.mumford_isUnit h.1 h.2.2.2.2).unit_spec

/-- This equality of ordinary ideals can be extended along a coefficient
map before applying the contraction and cancellation argument. -/
theorem clear_rational_relation {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f =
      (diskDivisor h atZero)^m) :
    ∃ (a b : Affine), b ≠ 0 ∧
      (f : FractionRing Affine) = algebraMap Affine (FractionRing Affine) a /
        algebraMap Affine (FractionRing Affine) b ∧
      Ideal.span {a} * rationalLeft x y atZero m n =
        Ideal.span {b} * rationalRight x y atZero m n := by
  let C : IdealUnit := if atZero then chartIdeal branch branch_valid else 1
  let p := chartIdeal (pointChart x y) (point_valid h)
  change (chartIdeal eleven eleven_valid / chartIdeal seed seed_valid)^n *
      toPrincipalIdeal Affine (FractionRing Affine) f = (p/C)^m at rel
  have H := clear_signed (chartIdeal eleven eleven_valid) (chartIdeal seed seed_valid) p C _ m n rel
  have cval : (C : FI) = (rationalCenterIdeal atZero : FI) := by
    cases atZero <;> simp [C,rationalCenterIdeal,chart_val]
  have V := congrArg (fun u : IdealUnit => (u : FI)) H
  have eq : FractionalIdeal.spanSingleton Affine⁰ (f : FractionRing Affine) *
      (rationalLeft x y atZero m n : FI) = (rationalRight x y atZero m n : FI) := by
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,coe_toPrincipalIdeal,chart_val,cval,
      FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow,rationalLeft,rationalRight,p] using V
  obtain ⟨a,b,t,repr⟩ := IsFractionRing.div_surjective Affine (f : FractionRing Affine)
  have bn : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t
  refine ⟨a,b,bn,repr.symm,FractionalIdeal.coeIdeal_injective (K := FractionRing Affine) ?_⟩
  have hb : algebraMap Affine (FractionRing Affine) b ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective Affine (FractionRing Affine)).ne bn
  have mult := congrArg (fun I : FI => FractionalIdeal.spanSingleton Affine⁰
    (algebraMap Affine (FractionRing Affine) b)*I) eq
  rw [←mul_assoc,FractionalIdeal.spanSingleton_mul_spanSingleton,←repr,
    mul_comm (algebraMap Affine (FractionRing Affine) b),div_mul_cancel₀ _ hb] at mult
  simpa only [FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_span_singleton] using mult

#print axioms clear_rational_relation

end
end MagicSquareCenter.MixedAbelSpecialization

