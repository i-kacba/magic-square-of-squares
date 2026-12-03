import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! A concrete two-star certificate using both coupled axis bounds. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical MagicSquareCenter

private def axisControl : AxisRow :=
  ⟨10,12,120,
    [.axis ⟨2, ![false,false,false], 2,0,1,1, ![true,true,false],0,2,true,false,true⟩] ++
      List.replicate 4 (.axis ⟨3, ![false,false,false], 1,0,2,0, ![true,true,false],1,1,false,false,false⟩)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem checkAxisControl : axisControl.checked = true := by decide +kernel

theorem square_excluded_0010_0012_0120 (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D (profile 10 12 120)) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False :=
  excluded_of_lines (axisControl.excluded checkAxisControl D) lines distinct fit

#print axioms square_excluded_0010_0012_0120
end ThreePrimeResidual.CubedContent
