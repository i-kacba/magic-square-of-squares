import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! A concrete two-star corner certificate. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical MagicSquareCenter

private def cornerControl : CornerRow :=
  ⟨10,102,120,List.replicate 16 (.content ⟨2, ![false,false,false], ![true,false,true],6,0,1⟩) ++
    List.replicate 3 (.corner 1 true) ++ [.corner 2 true]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem checkCornerControl : cornerControl.checked = true := by decide +kernel

theorem square_excluded_0010_0102_0120 (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D (profile 10 102 120)) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False :=
  excluded_of_lines (cornerControl.excluded checkCornerControl D) lines distinct fit

#print axioms square_excluded_0010_0102_0120
end ThreePrimeResidual.CubedContent
