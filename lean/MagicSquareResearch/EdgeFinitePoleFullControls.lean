import MagicSquareResearch.EdgeFinitePoleFullMinima
import Mathlib.Tactic.NormNum.Prime

/-! Explicit residue roots and kernel checks of lifts to the fifth power. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

theorem finite_pole_full_controls (j : Fin 3) :
    let p:=finitePoleFullMinimum j
    p.Prime ∧ p%8=1 ∧ ¬p∣6545 ∧ FinitePoleAdmissible p j := by
  fin_cases j
  · let r : Fin 4 → ZMod 3049 := ![958,747,909,980]
    exact ⟨by change Nat.Prime 3049; norm_num,by decide,by decide,⟨⟨251,160,by decide,by decide,by decide,by decide⟩,
      (fun i => ⟨r i,by fin_cases i <;> decide +kernel⟩),942,by decide⟩⟩
  · let r : Fin 4 → ZMod 19441 := ![8290,654,5477,3026]
    exact ⟨by change Nat.Prime 19441; norm_num,by decide,by decide,⟨⟨3954,5834,by decide,by decide,by decide,by decide⟩,
      (fun i => ⟨r i,by fin_cases i <;> decide +kernel⟩),6108,by decide⟩⟩
  · let r : Fin 4 → ZMod 12289 := ![3935,907,5328,4170]
    exact ⟨by change Nat.Prime 12289; norm_num,by decide,by decide,⟨⟨978,524,by decide,by decide,by decide,by decide⟩,
      (fun i => ⟨r i,by fin_cases i <;> decide +kernel⟩),3435,by decide⟩⟩

theorem finite_pole_full_isLeast (j : Fin 3) :
    IsLeast {p : ℕ | p.Prime ∧ p%8=1 ∧ ¬p∣6545 ∧ FinitePoleAdmissible p j}
      (finitePoleFullMinimum j) := by
  refine ⟨finite_pole_full_controls j,?_⟩
  rintro p ⟨hp,h8,hc,h⟩
  exact finite_pole_full_minimum hp h8 (finite_pole_good_of_mod_eight hp h8 hc) j h

theorem finite_pole_full_padic_control (j : Fin 3) :
    let p:=finitePoleFullMinimum j
    ∃ hp : p.Prime, let _ : Fact p.Prime := ⟨hp⟩
                    FinitePoleLocal j (p:ℤ_[p]) := by
  let p:=finitePoleFullMinimum j
  obtain ⟨hp,h8,hc,h⟩ := finite_pole_full_controls j
  let _ : Fact p.Prime := ⟨hp⟩
  have good := finite_pole_good_of_mod_eight hp h8 hc
  have hr : PadicInt.toZMod (p:ℤ_[p])=0 := by simp
  have hn : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact ⟨hp,(finite_pole_local_iff j good h8 hr hn).mpr h⟩

/-- A modular certificate keeps the ordinate scaled by x², and each
signed test scaled by the square of its denominator. -/
def FinitePoleModControl {K : Type} [CommRing K] (j : Fin 3) (x b c Y : K)
    (r : Fin 4 → K) (sPlus sMinus : Fin 3 → K) : Prop :=
  let t := finitePoleAbscissa j x
  let y := x^2*Y
  x ≠ 0 ∧
  (finitePoleQuarticCoeff j : K)*b^4=finitePoleLeftValue j x ∧
  (finitePoleQuarticCoeff j : K)*c^4=finitePoleRightValue j x ∧
  Y=6545*(b*c)^2 ∧ y^2=t*(t+51)*(t+4851) ∧
  (∀ i : Fin 4, factors t 1 i=(upperCover i:K)*(r i)^2) ∧
  (∀ i : Fin 3, finiteScaledTest x Y t 1 i=(sPlus i)^2) ∧
  (∀ i : Fin 3, finiteScaledTest x Y t (-1) i=(sMinus i)^2)

private instance {m : ℕ} (j : Fin 3) (x b c Y : ZMod m)
    (r : Fin 4 → ZMod m) (sPlus sMinus : Fin 3 → ZMod m) :
    Decidable (FinitePoleModControl j x b c Y r sPlus sMinus) := by
  unfold FinitePoleModControl
  infer_instance

theorem finite_full_A_mod_pow_five :
    FinitePoleModControl (K := ZMod (3049^5)) 0 3049
      38308137780040447 43413006782985247 131726533975548345
      ![257318783282402442,198314754730626473,256192468363142997,231431928137596192]
      ![97134636709252282,259732988457499239,200688807228471065]
      ![239403292708635170,41078648540533574,89673966859589138] := by decide +kernel

theorem finite_full_B_mod_pow_five :
    FinitePoleModControl (K := ZMod (19441^5)) 1 19441
      2249429860429392814640 256916045005094072908 2673158821474801096790
      ![797285444477200038084,1377881960970941776232,89080975262129684454,2448760199296414241640]
      ![626068263851806231671,1322354574642423591547,571510564451715621719]
      ![785264073655598099773,848613070625764830417,2273843603225513096215] := by decide +kernel

theorem finite_full_C_mod_pow_five :
    FinitePoleModControl (K := ZMod (12289^5)) 2 12289
      34539965500895870900 156159504342681050466 241181777579196324391
      ![68006694677934250496,274277082185619924348,193474202668517854919,95369517731355443911]
      ![39258424943410204832,241128742604187127589,258179450437027099875]
      ![99269833633065982959,172430093995471702885,242998834934810397744] := by decide +kernel

#print axioms finite_pole_full_controls
#print axioms finite_pole_full_isLeast
#print axioms finite_pole_full_padic_control
#print axioms finite_full_A_mod_pow_five
#print axioms finite_full_B_mod_pow_five
#print axioms finite_full_C_mod_pow_five

end MagicSquares.Witness.EdgeSieve
