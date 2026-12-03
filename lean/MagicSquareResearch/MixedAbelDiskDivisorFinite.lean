import MagicSquareResearch.MixedAbelDiskDivisorFactor
import MagicSquareResearch.MixedAbelDiskDivisorReciprocal
import MagicSquareResearch.MixedAbelSpecializationRelation
import MagicSquareResearch.MixedAbelRelationDisk

/-! Exact factors of a principal function satisfying the Abel relation. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open Polynomial MixedCantorLog MixedAbelKernel MixedAbelRelation
open MixedCantorGeometry (Affine mumford)
open MixedAbelSpecialization (rationalCenterIdeal clear_rational_relation)
open scoped PowerSeries
noncomputable section

local instance primeSevenAtDivisorFinite : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "T" => (PowerSeries.X : Series)

abbrev HasParameter (S : FiniteChart) :=
  ∃ t : O, S.x=PowerSeries.C t+T ∨ S.y=PowerSeries.C t+T

theorem finite_relation (S : FiniteChart) (param : HasParameter S)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (z : Bool)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h z)^m)
    {e s p c : Disk} (en : e≠0) (sn : s≠0) (pn : p≠0) (cn : c≠0)
    (Ein : (mumford eleven).map (restrictFinite S)=scalarIdeal e)
    (Sin : (mumford seed).map (restrictFinite S)=scalarIdeal s)
    (Pin : (mumford (pointChart x y)).map (restrictFinite S)=scalarIdeal p)
    (Cin : (rationalCenterIdeal z).map (restrictFinite S)=scalarIdeal c) :
    ∃ u : Diskˣ, restrictFunction S param f =
      frac (u:Disk)*((frac s)^n/(frac e)^n)*((frac p)^m/(frac c)^m) := by
  obtain ⟨a,b,bn,repr,E⟩ := clear_rational_relation h z m n f rel
  rw [repr]
  exact restrict_cleared_relation S param bn (rationalCenterIdeal z) en sn pn cn m n
    Ein Sin Pin Cin E

private theorem norm_small {x : ℚ} (h : 7∣x.num.natAbs) : ‖(x:K)‖<1 := by
  have hn : ¬7∣x.den := by
    intro hd
    have H := Nat.dvd_gcd h hd
    rw [x.reduced.gcd_eq_one] at H
    exact (by decide : ¬7∣1) H
  have D : ‖(x.den:K)‖=1 := Padic.norm_natCast_eq_one_iff.mpr
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn)
  have N : ‖(x.num:K)‖<1 := Padic.norm_intCast_lt_one_iff.mpr (Int.natCast_dvd.mpr h)
  rw [←x.num_div_den]
  push_cast
  rwa [norm_div,D,div_one]

private theorem zero_lifts {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : 7∣x.num.natAbs) :
    ∃ a b : O, (a:K)=(x:K) ∧ (b:K)=(y:K) ∧ residue7 a=0 ∧ residue7 b=0 ∧
      b^2=g.eval a := by
  have xs := norm_small hx
  have ys := (MixedChabautyDisk.affine_parameter h hx).1.trans_lt (by norm_num : (1:ℝ)/7<1)
  let a : O := ⟨(x:K),xs.le⟩
  let b : O := ⟨(y:K),ys.le⟩
  refine ⟨a,b,rfl,rfl,(residue_eq_zero_iff_small a).mpr xs,
    (residue_eq_zero_iff_small b).mpr ys,?_⟩
  rw [eval_g]
  apply Subtype.ext
  change (y:K)^2=model (x:K)
  unfold model MixedPairHalf.D at *
  exact_mod_cast h

private theorem one_span : scalarIdeal 1=(⊤:Ideal Disk) := Ideal.span_singleton_one

private theorem center_point : branch=pointChart 0 0 := by
  simp [MixedCantorLog.branch,pointChart]

theorem zero_param (t : Series)
    (eq : aeval t (MixedChabautyDisk.zeroPolynomial O)=T^2) :
    HasParameter (zeroChart t eq) := ⟨0,Or.inr (by simp [zeroChart])⟩

private theorem zero_ideal {t : Series} (t0 : t.constantCoeff=0)
    (eq : aeval t (MixedChabautyDisk.zeroPolynomial O)=T^2)
    {a b : O} (az : residue7 a=0) (point : b^2=g.eval a) :
    localPointIdeal (zeroChart t eq).x (zeroChart t eq).y a b=scalarIdeal (factor b) := by
  apply branch_point_ideal (zeroChart t eq).equation point
  · simpa only [zeroChart,t0,map_zero] using az.symm
  · apply unit_of_residue
    rw [eval_g_derivative,residue_derivative,az]
    decide +kernel
  · rfl

/-- On the zero disk both anchor ideals are units. -/
theorem zero_relation (P : LocalPair seed 32 16 23 14)
    (Q : LocalPair eleven 39 44 23 7) {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (loc : 7∣x.num.natAbs) (t : Series) (t0 : t.constantCoeff=0)
    (eq : aeval t (MixedChabautyDisk.zeroPolynomial O)=T^2)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h true)^m) :
    ∃ (q : O) (u : Diskˣ), (q:K)=(y:K) ∧ ‖q‖<1 ∧
      restrictFunction (zeroChart t eq) (zero_param t eq) f =
        frac (u:Disk)*((frac (factor q))^m/(frac (factor 0))^m) := by
  let S := zeroChart t eq
  have S0 : residue7 S.x.constantCoeff=0 := by simp [S,zeroChart,t0]
  have oa : residue7 S.x.constantCoeff≠4 := by rw [S0]; decide
  have ba : residue7 S.x.constantCoeff≠2 := by rw [S0]; decide
  have E := (map_lifted_chart_away S Q (by decide) (by decide) (by decide) (by decide) oa ba).trans
    one_span.symm
  have B := (map_lifted_chart_away S P (by decide) (by decide) (by decide) (by decide) oa ba).trans
    one_span.symm
  obtain ⟨a,b,ha,hb,az,bz,on⟩ := zero_lifts h loc
  have A := (map_integral_point S ha hb).trans (zero_ideal t0 eq az on)
  have C : (rationalCenterIdeal true).map (restrictFinite S)=scalarIdeal (factor 0) := by
    rw [rationalCenterIdeal,if_pos rfl,center_point,
      map_integral_point S (a:=0) (b:=0) (by simp) (by simp)]
    exact zero_ideal t0 eq (by simp) (by simp [eval_g,model])
  obtain ⟨u,hu⟩ := finite_relation S (zero_param t eq) h true m n f rel
    one_ne_zero one_ne_zero (factor_ne_zero _) (factor_ne_zero _) E B A C
  exact ⟨b,u,hb,(residue_eq_zero_iff_small b).mp bz,
    by simpa only [map_one,one_zpow,div_one,mul_one] using hu⟩


def anchorChart (P : LocalPair seed 32 16 23 14) (ordinary : Bool) : FiniteChart :=
  if ordinary then ordinaryChart (seriesAt (seedCenter P)) else branchChart (seriesAt (seedCenter P))

def anchorParameter (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (ordinary : Bool) : O :=
  if ordinary then Q.xOrd-P.xOrd
  else (Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c)

theorem anchor_has_parameter (P : LocalPair seed 32 16 23 14) (ordinary : Bool) :
    HasParameter (anchorChart P ordinary) := by
  cases ordinary
  · exact ⟨P.d*P.xBranch+P.c,Or.inr rfl⟩
  · exact ⟨P.xOrd,Or.inl rfl⟩

private theorem candidate_away (S : FiniteChart) (S0 : residue7 S.x.constantCoeff≠0)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (z : Bool) (loc : inDisk z x) :
    (mumford (pointChart x y)).map (restrictFinite S)=scalarIdeal 1 := by
  rw [one_span]
  cases z with
  | false => exact foreign_at_infinity S x y loc
  | true =>
    obtain ⟨a,b,ha,hb,az,_,_⟩ := zero_lifts h loc
    rw [map_integral_point S ha hb]
    exact point_ideal_away_x _ _ _ _ (by rwa [az])

private theorem center_away (S : FiniteChart) (S0 : residue7 S.x.constantCoeff≠0) (z : Bool) :
    (rationalCenterIdeal z).map (restrictFinite S)=scalarIdeal 1 := by
  cases z with
  | false => simp [rationalCenterIdeal,one_span,Ideal.map_top]
  | true =>
    rw [rationalCenterIdeal,if_pos rfl,center_point,
      map_integral_point S (a:=0) (b:=0) (by simp) (by simp),one_span]
    exact point_ideal_away_x _ _ _ _ (by simpa only [map_zero] using S0)

/-- Restriction to either of the two anchor disks with seed as its center. -/
theorem anchor_relation (P : LocalPair seed 32 16 23 14)
    (Q : LocalPair eleven 39 44 23 7) (ordinary : Bool)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (z : Bool) (loc : inDisk z x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h z)^m) :
    ∃ u : Diskˣ, restrictFunction (anchorChart P ordinary) (anchor_has_parameter P ordinary) f =
      frac (u:Disk)*((frac (factor 0))^n/(frac (factor (anchorParameter P Q ordinary)))^n) := by
  let S := seriesAt (seedCenter P)
  let F := anchorChart P ordinary
  have F0 : residue7 F.x.constantCoeff≠0 := by
    cases ordinary
    · change residue7 S.xBranch.constantCoeff≠0
      rw [S.xBranch_center,(seedCenter P).xBranch_mod]
      decide
    · change residue7 (PowerSeries.C (seedCenter P).xOrd+T).constantCoeff≠0
      simp only [map_add,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,add_zero,
        (seedCenter P).xOrd_mod]
      decide
  have E : (mumford eleven).map (restrictFinite F)=scalarIdeal (factor (anchorParameter P Q ordinary)) := by
    cases ordinary
    · exact branch_anchor_factor S Q (by decide) (by decide) (by decide) (by decide)
    · exact ordinary_anchor_factor S Q (by decide) (by decide) (by decide) (by decide)
  have U : (mumford seed).map (restrictFinite F)=scalarIdeal (factor 0) := by
    cases ordinary
    · have h := branch_anchor_factor S P (by decide) (by decide) (by decide) (by decide)
      change (mumford seed).map (restrictFinite (branchChart S))=
        scalarIdeal (factor ((P.d*P.xBranch+P.c)-(P.d*P.xBranch+P.c))) at h
      change (mumford seed).map (restrictFinite (branchChart S))=scalarIdeal (factor 0)
      simpa only [sub_self] using h
    · have h := ordinary_anchor_factor S P (by decide) (by decide) (by decide) (by decide)
      change (mumford seed).map (restrictFinite (ordinaryChart S))=
        scalarIdeal (factor (P.xOrd-P.xOrd)) at h
      change (mumford seed).map (restrictFinite (ordinaryChart S))=scalarIdeal (factor 0)
      simpa only [sub_self] using h
  obtain ⟨u,hu⟩ := finite_relation F (anchor_has_parameter P ordinary) h z m n f rel
    (factor_ne_zero _) (factor_ne_zero _) one_ne_zero one_ne_zero E U
    (candidate_away F F0 h z loc) (center_away F F0 z)
  exact ⟨u,by simpa only [map_one,one_zpow,div_one,mul_one] using hu⟩

#print axioms anchor_relation
#print axioms finite_relation
#print axioms zero_relation
end
end MagicSquareCenter.MixedAbelDiskDivisor
