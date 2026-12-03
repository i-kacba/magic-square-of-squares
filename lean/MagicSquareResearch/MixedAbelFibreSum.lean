import MagicSquareResearch.MixedAbelTraceSupportSeven
import MagicSquareResearch.MixedAbelDiskDivisorReciprocal
import MagicSquareResearch.MixedAbelThreeDisks

/-! Disjointness and enumeration of the six finite fibres in the global residue sum. -/
namespace MagicSquareCenter.MixedAbelFibreSum
open MixedCantorLog MixedAbelRelation MixedAbelTraceSupport
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

private theorem distinct_mod {v w : O} {a b : ZMod 49}
    (hv : residue49 v=a) (hw : residue49 w=b) (ne : a≠b) : (v:K)≠(w:K) :=
  fun eq => ne (hv.symm.trans ((congrArg residue49 (Subtype.ext eq)).trans hw))

theorem anchor_parameters_ne (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) :
    ordParameter P Q≠0 ∧ ramParameter P Q≠0 := by
  constructor
  · have ne := distinct_mod Q.xOrd_residue P.xOrd_residue (by decide)
    simpa only [ordParameter,PadicInt.coe_sub,sub_ne_zero] using ne
  · have ne := distinct_mod Q.yBranch_residue P.yBranch_residue (by decide)
    simpa only [ramParameter,PadicInt.coe_sub,sub_ne_zero] using ne

theorem moving_parameter_ne {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (xn : x≠0)
    (z : Bool) : parameter z x y≠0 := by
  have yn := tested_ordinate_nonzero h xn
  cases z with
  | true => exact yn
  | false => exact div_ne_zero yn (pow_ne_zero _ (by exact_mod_cast xn))

theorem norm_one_of_residue {v : O} {a : ZMod 49}
    (hv : residue49 v=a) (hn : (ZMod.cast a : ZMod 7)≠0) : ‖(v:K)‖=1 := by
  apply le_antisymm v.property
  apply le_of_not_gt
  intro small
  have E := (residue_eq_zero_iff_small v).mpr small
  rw [←residue_compatible,hv] at E
  exact hn E

theorem norm_ne_one_of_disk {x : ℚ} {z : Bool} (loc : inDisk z x) : ‖(x:K)‖≠1 := by
  intro unit
  cases z with
  | false =>
    have H := MixedAbelDiskDivisor.norm_reciprocal_small loc
    simpa only [norm_inv,unit,inv_one,lt_self_iff_false] using H
  | true =>
    have h : 7∣x.num.natAbs := loc
    have hd : ¬7∣x.den := by
      intro hd
      have E := Nat.dvd_gcd h hd
      rw [x.reduced.gcd_eq_one] at E
      exact (by decide : ¬7∣1) E
    have D := Padic.norm_natCast_eq_one_iff.mpr ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hd)
    have N : ‖(x.num:K)‖<1 := Padic.norm_intCast_lt_one_iff.mpr (Int.natCast_dvd.mpr h)
    rw [←x.num_div_den] at unit
    push_cast at unit
    rw [norm_div,D,div_one] at unit
    exact N.ne unit

theorem six_fibre_sum (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    {x : ℚ} {z : Bool} (loc : inDisk z x) (xn : x≠0) (R : K → K) :
    (∑ a ∈ (supportOver K x).roots.toFinset, R a) =
      R Q.xOrd + R Q.xBranch + R P.xOrd + R P.xBranch + R (x:K) + R 0 := by
  classical
  have setEq : (supportOver K x).roots.toFinset =
      {(Q.xOrd:K),(Q.xBranch:K),(P.xOrd:K),(P.xBranch:K),(x:K),0} := by
    ext a
    simp only [mem_supportOver_seven_iff P Q x,Finset.mem_insert,Finset.mem_singleton]
  have qo_qb := distinct_mod Q.xOrd_residue Q.xBranch_residue (by decide)
  have qo_po := distinct_mod Q.xOrd_residue P.xOrd_residue (by decide)
  have qo_pb := distinct_mod Q.xOrd_residue P.xBranch_residue (by decide)
  have qb_po := distinct_mod Q.xBranch_residue P.xOrd_residue (by decide)
  have po_pb := distinct_mod P.xOrd_residue P.xBranch_residue (by decide)
  have qb_pb : (Q.xBranch:K)≠(P.xBranch:K) := by
    intro E
    have X : Q.xBranch=P.xBranch := Subtype.ext E
    have sq := Q.onCurveBranch.trans ((congrArg model X).trans P.onCurveBranch.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|eq
    · have h := congrArg residue49 eq
      rw [Q.yBranch_residue,P.yBranch_residue] at h
      exact (by decide : (7:ZMod 49)≠14) h
    · have h := congrArg residue49 eq
      rw [Q.yBranch_residue,map_neg,P.yBranch_residue] at h
      exact (by decide : (7:ZMod 49)≠ -14) h
  have nx := norm_ne_one_of_disk loc
  have away {v : O} (h : ‖(v:K)‖=1) : (v:K)≠(x:K) ∧ (v:K)≠0 :=
    ⟨fun e => nx (e ▸ h), fun e => by rw [e,norm_zero] at h; exact zero_ne_one h⟩
  obtain ⟨qox,qoz⟩ := away (norm_one_of_residue Q.xOrd_residue (by decide))
  obtain ⟨qbx,qbz⟩ := away (norm_one_of_residue Q.xBranch_residue (by decide))
  obtain ⟨pox,poz⟩ := away (norm_one_of_residue P.xOrd_residue (by decide))
  obtain ⟨pbx,pbz⟩ := away (norm_one_of_residue P.xBranch_residue (by decide))
  have xz : (x:K)≠0 := by exact_mod_cast xn
  rw [setEq]
  simp [qo_qb,qo_po,qo_pb,qb_po,qb_pb,po_pb,qox,qoz,qbx,qbz,pox,poz,pbx,pbz,xz,add_assoc]

/-- Only residues on the rational line occur in this identity. A lift to
a curve chart can be chosen independently in each of the six fibres. -/
theorem six_trace_sum (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (z : Bool) (loc : inDisk z x) (xn : x≠0)
    (m n : ℤ) (f : (FractionRing MixedCantorGeometry.Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal _ _ f=(diskDivisor h z)^m)
    (c : Kˣ) (N : ℕ) (A : Polynomial K) :
    let t := (logApprox (f : FractionRing MixedCantorGeometry.Affine) c N).im *
      MixedAbelGlobalResidue.pRat A
    let R := fun x => MixedAbelGlobalResidue.resFinite x t
    R Q.xOrd + R Q.xBranch + R P.xOrd + R P.xBranch + R (x:K) + R 0 +
      MixedAbelGlobalResidue.resInfinity t = 0 := by
  classical
  intro t R
  rw [←six_fibre_sum P Q loc xn R]
  obtain ⟨outside,sum⟩ := MixedAbelGlobalResidue.line_residue_sum t
    (logApprox_trace_splits_seven h z m n f rel c N A)
  have extend : (∑ a∈t.denom.roots.toFinset, R a) =
      ∑ a∈(supportOver K x).roots.toFinset, R a :=
    Finset.sum_subset (logApprox_trace_roots h z m n f rel c N A) (fun a _ ha => outside a ha)
  rw [←extend]
  exact sum

#print axioms six_trace_sum

#print axioms six_fibre_sum
end
end MagicSquareCenter.MixedAbelFibreSum
