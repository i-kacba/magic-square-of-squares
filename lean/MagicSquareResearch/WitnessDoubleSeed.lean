import MagicSquareResearch.WitnessBremnerPencil

/-! Arithmetic for common square forms on a line through two grid seeds. -/

namespace MagicSquares.Witness.DoubleSeed

theorem equal_normalized_slopes {a b x y : ℚ} (ha : a≠0) (hb : b≠0) :
    ((x-a)/a=(y-b)/b) ↔ x*b=y*a := by
  constructor
  · intro h
    have e := (div_eq_div_iff ha hb).mp h
    linear_combination e
  · intro h
    apply (div_eq_div_iff ha hb).mpr
    linear_combination h

theorem proportional_on_line {a b x y t : ℚ} (h : x*b=y*a) :
    b*(a+(x-a)*t)=a*(b+(y-b)*t) := by
  linear_combination t*h

private def first : ℚ × ℚ :=
  (193407913243882469426878584/127640149845339190546924200625,
   5093900223631195198719536424/5105605993813567621876968025)

private def second : ℚ × ℚ :=
  (-174876618711017279729314553749656/208675532881427617707051554100625,
   1262781965603642995707892006584/8347021315257104708282062164025)

private def parameter : ℚ :=
  60198027982784691346814669853509133017011819552823474563806821468756227056967019585088878796906107383839723820617259188707992258681673807 /
  51292435182150046367013996435299806822860595309555319842633791330261883366380755796335100460711830549651275768331882412119106553536440025

private def fields (a b : ℚ) : Fin 8 → ℚ :=
  ![1+a,1+b,1-b,1+a+b,1-a-b,1+a-b,1-a,1-a+b]

private def commonTriple (a b : ℚ) : Fin 3 → ℚ := ![1+a,1+a+b,1+a-b]

private def e : ℤ := 19250658279420838677973268153823084550343606237566197052651644228290825

private def controlPoint : ℚ × ℚ :=
  (first.1+parameter*(second.1-first.1),first.2+parameter*(second.2-first.2))

private def controlGrid : Fin 3 → Fin 3 → ℤ :=
  MagicSquareCenter.grid (e^2) (((e:ℚ)^2*controlPoint.1).num) (((e:ℚ)^2*controlPoint.2).num)

set_option maxHeartbeats 0 in
theorem control_certificate :
    let c := commonTriple first.1 first.2
    let d (i : Fin 3) := commonTriple second.1 second.2 i-c i
    let K := d 0*d 1*d 2
    let f (i : Fin 3) := K*c i/d i
    let a := f 0+f 1+f 2
    let b := f 0*f 1+f 0*f 2+f 1*f 2
    let P : ℚ × ℚ := (0,K*Rat.sqrt (c 0)*Rat.sqrt (c 1)*Rat.sqrt (c 2))
    let Q : ℚ × ℚ := (K,K*Rat.sqrt (c 0+d 0)*Rat.sqrt (c 1+d 1)*Rat.sqrt (c 2+d 2))
    let add := CenterFirst.addAffine a b
    let g := controlGrid
    ((Finset.univ : Finset (Fin 8)).filter (fun i =>
      IsSquare (fields first.1 first.2 i) ∧ IsSquare (fields second.1 second.2 i))).card=5 ∧
    K≠0 ∧ P.2^2=f 0*f 1*f 2 ∧ Q.2^2=(K+f 0)*(K+f 1)*(K+f 2) ∧
    (add (add P P) Q).1=K*parameter ∧
    ((e:ℚ)^2*controlPoint.1).den=1 ∧ ((e:ℚ)^2*controlPoint.2).den=1 ∧
    MagicSquareCenter.Lines g (3*e^2) ∧ (∀ i j, 0<g i j) ∧ Function.Injective2 g ∧
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => IsSquare (g p.1 p.2 : ℚ))).card=4 := by
  unfold first second parameter commonTriple fields CenterFirst.addAffine
    controlPoint controlGrid MagicSquareCenter.grid MagicSquareCenter.Lines Function.Injective2 e
  decide +kernel

#print axioms equal_normalized_slopes
#print axioms proportional_on_line
#print axioms control_certificate

end MagicSquares.Witness.DoubleSeed
