import MagicSquareResearch.MixedAbelSpecialization
import MagicSquareResearch.MixedAbelSpecializationCurve

/-! A factor supported away from the special affine chart can be omitted
in specialization even before a companion has been constructed for it. -/
namespace MagicSquareCenter.MixedAbelSpecialization

section

variable {A S G : Type*} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
variable [CommRing G] [Algebra A G]

/-- Sandwich the extra factor between a principal ideal reducing to one
and the top ideal. Contract both inclusions before reducing. -/
theorem associated_reduction_of_away_relation
    (red : A →+* S) {p : A} (pn : p ≠ 0) (ker : RingHom.ker red = Ideal.span {p})
    [IsLocalization (Submonoid.powers p) G]
    {I I' J J' H : Ideal A} {a b u v w : A}
    (NI : I*I' = Ideal.span {u}) (NJ : J*J' = Ideal.span {v})
    (hu : red u ≠ 0) (hv : red v ≠ 0) (ha : red a ≠ 0) (hb : red b ≠ 0)
    (wH : w ∈ H) (hw : red w = 1) (balance : I.map red = J.map red)
    (generic : ((Ideal.span {a}*I)*H).map (algebraMap A G) =
      (Ideal.span {b}*J).map (algebraMap A G)) :
    Associated (red a) (red b) := by
  let L : Ideal A := Ideal.span {a}*I
  let R : Ideal A := Ideal.span {b}*J
  let W : Ideal A := Ideal.span {w}*L
  let ι := algebraMap A G
  have nL : L*I' = Ideal.span {a*u} := by
    dsimp only [L]
    rw [mul_assoc,NI,Ideal.span_singleton_mul_span_singleton]
  have nR : R*J' = Ideal.span {b*v} := by
    dsimp only [R]
    rw [mul_assoc,NJ,Ideal.span_singleton_mul_span_singleton]
  have nW : W*I' = Ideal.span {w*(a*u)} := by
    dsimp only [W]
    rw [mul_assoc,nL,Ideal.span_singleton_mul_span_singleton]
  have hL : red (a*u) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha hu
  have hR : red (b*v) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hv
  have hW : red (w*(a*u)) ≠ 0 := by rw [map_mul,hw,one_mul]; exact hL
  have cL := contract_of_companion (G := G) red pn ker nL hL
  have cR := contract_of_companion (G := G) red pn ker nR hR
  have cW := contract_of_companion (G := G) red pn ker nW hW
  have lo : W ≤ L*H := by
    dsimp only [W]
    rw [mul_comm (Ideal.span {w}) L]
    exact Ideal.mul_mono_right ((Ideal.span_singleton_le_iff_mem H).mpr wH)
  have hi : L*H ≤ L := Ideal.mul_le_left
  have fLo : W.map ι ≤ R.map ι := (Ideal.map_mono lo).trans_eq generic
  have fHi : R.map ι ≤ L.map ι := generic.symm.le.trans (Ideal.map_mono hi)
  have iLo : W ≤ R := by
    have H := Ideal.comap_mono (f := ι) fLo
    simpa only [ι,cW,cR] using H
  have iHi : R ≤ L := by
    have H := Ideal.comap_mono (f := ι) fHi
    simpa only [ι,cR,cL] using H
  have redW : W.map red = L.map red := by
    dsimp only [W]
    rw [Ideal.map_mul,Ideal.map_span,Set.image_singleton,hw,Ideal.span_singleton_one,
      Ideal.top_mul]
  have E : L.map red = R.map red := le_antisymm (redW ▸ Ideal.map_mono iLo) (Ideal.map_mono iHi)
  simp only [L,R,Ideal.map_mul,Ideal.map_span,Set.image_singleton,←balance] at E
  have prod := congrArg (Ideal.map red) NI
  simp only [Ideal.map_mul,Ideal.map_span,Set.image_singleton] at prod
  have C := congrArg (fun K : Ideal S => K * I'.map red) E
  simp only [mul_assoc,prod] at C
  exact Ideal.span_singleton_eq_span_singleton.mp ((Ideal.span_singleton_mul_left_inj hu).mp C)

#print axioms associated_reduction_of_away_relation

end
end MagicSquareCenter.MixedAbelSpecialization

