import MagicSquareResearch.EFESaturatedCertificateCore

/-! Generated coefficient tables. The Lean proofs check the integral identities,
coefficient gcds and modular exclusions for every row. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open FullPrime


def data17 (first s t v : Bool) : Data :=
  match first, s, t, v with
  | true, false, false, false => ⟨19, 12, some false, [86586828, 524260015, -1254198388, -715220370, 1254198388, 524260015, -86586828]⟩
  | true, false, false, true => ⟨31, 4, none, [3896407260, -55394723073, -35170854000, 247327744783, 78547277160, -247327744783, -35170854000, 55394723073, 3896407260]⟩
  | true, false, true, false => ⟨19, 6, some true, [-83324915, -994437904, -1847065315, 3374265056, 1847065315, -994437904, 83324915]⟩
  | true, false, true, true => ⟨31, 4, none, [999898980, -20285893891, -23584820880, 282436573965, 107512359960, -282436573965, -23584820880, 20285893891, 999898980]⟩
  | true, true, false, false => ⟨19, 4, none, [-2147506980, 41726457091, 47760477840, -260996010765, -56865830040, 260996010765, 47760477840, -41726457091, -2147506980]⟩
  | true, true, false, true => ⟨37, 2, some true, [187250325, 4222089328, 5478471525, -7645243936, -5478471525, 4222089328, -187250325]⟩
  | true, true, true, false => ⟨19, 4, none, [2147506980, 33954159873, 30580422000, -268768307983, -99815969640, 268768307983, 30580422000, -33954159873, 2147506980]⟩
  | true, true, true, true => ⟨37, 4, some false, [49933420, -1510055625, 4072289068, 2271109950, -4072289068, -1510055625, -49933420]⟩
  | false, false, false, false => ⟨11, 4, none, [-5819736660, 37712220927, 72242009040, -232896357617, -157240107960, 232896357617, 72242009040, -37712220927, -5819736660]⟩
  | false, false, false, true => ⟨3, 6, some true, [-222694225, -1156692912, 2042841535, 2233678240, -2042841535, -1156692912, 222694225]⟩
  | false, false, true, false => ⟨11, 4, none, [-1524722700, 29939923709, 55061953200, -240668654835, -200190247560, 240668654835, 55061953200, -29939923709, -1524722700]⟩
  | false, false, true, true => ⟨3, 12, some false, [-4981724, -343689715, -1141747740, 1578156330, 1141747740, -343689715, 4981724]⟩
  | false, true, false, false => ⟨29, 4, none, [-224177580, -16271657727, -67651577040, 254336920817, 178508800440, -254336920817, -67651577040, 16271657727, -224177580]⟩
  | false, true, false, true => ⟨19, 2, some true, [730807095, 2231303120, -6065800185, -9178585952, 6065800185, 2231303120, -730807095]⟩
  | false, true, true, false => ⟨29, 4, none, [2672330700, -51380486909, -79237610160, 219228091635, 149543717640, -219228091635, -79237610160, 51380486909, 2672330700]⟩
  | false, true, true, true => ⟨19, 4, some false, [-294748732, 968344725, 3115549316, -4859917830, -3115549316, 968344725, 294748732]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem data17_valid (first s t v : Bool) :
    (data17 first s t v).Valid first s t v ⟨1, 4⟩ := by
  cases first <;> cases s <;> cases t <;> cases v
  all_goals
    refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro x y
      rw [det_coords]
      norm_num [data17, axisValue, eval, errorPlus, errorMinus, signed, proj,
        Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
    · dsimp only [data17]
      apply noRoot_of_fin <;> decide +kernel

#print axioms data17_valid
end ThreePrimeResidual.EFESaturatedCertificate
