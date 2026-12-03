import MagicSquareResearch.RationalCornerTests

/-! Exact dual-conic coverage and square-class obstructions. -/

namespace MagicSquares.Witness.TangentConic

private def labels : Fin 9 → ℤ × ℤ :=
  ![(-1,-1),(-1,0),(-1,1),(0,-1),(0,0),(0,1),(1,-1),(1,0),(1,1)]

private def dual (i : Fin 4) : Fin 6 → ℤ :=
  ![![0,1,-2,-2,-2,4], ![2,0,0,-2,-1,-2],
    ![4,-1,0,-2,0,-4], ![6,-1,-1,-4,-1,-4]] i

private def atDual (D : Fin 6 → ℤ) (x y : ℤ) : ℤ :=
  D 0+2*D 1*x+2*D 2*y+D 3*x^2+2*D 4*x*y+D 5*y^2

private def det (D : Fin 6 → ℤ) : ℤ :=
  D 0*D 3*D 5+2*D 1*D 2*D 4-D 0*(D 4)^2-D 3*(D 2)^2-D 5*(D 1)^2

private abbrev collinear (i j k : Fin 9) : Prop :=
  let (a,b) := labels i
  let (c,d) := labels j
  let (e,f) := labels k
  (c-a)*(f-b)=(d-b)*(e-a)

private def inGeneralPosition (S : Finset (Fin 9)) : Bool :=
  decide (∀ i j k : Fin 9, i∈S → j∈S → k∈S → i<j → j<k → ¬ collinear i j k)

private def transformed (i : Fin 9) (swap s t : Bool) : ℤ × ℤ :=
  let (a,b) := labels i
  let u := if swap then b else a
  let v := if swap then a else b
  (if s then -u else u, if t then -v else v)

private def tangentSet (j : Fin 4 × Bool × Bool × Bool) : Finset (Fin 9) :=
  Finset.univ.filter fun i =>
    let (a,b) := transformed i j.2.1 j.2.2.1 j.2.2.2
    atDual (dual j.1) a b=0

private def tangentOrbit : Finset (Finset (Fin 9)) := Finset.univ.image tangentSet

set_option maxHeartbeats 0 in
theorem five_tangent_arithmetic :
    let five := (Finset.univ : Finset (Fin 9)).powersetCard 5
    let viable := five.filter (fun S => inGeneralPosition S)
    five.card=126 ∧ viable.card=28 ∧ tangentOrbit.card=18 ∧
    viable=tangentOrbit.biUnion (fun S => S.powersetCard 5) ∧
    (∀ i : Fin 4, det (dual i)≠0) ∧
    (tangentOrbit.filter (fun t => t.card=6)).card=2 := by
  unfold tangentOrbit tangentSet transformed atDual det dual inGeneralPosition collinear labels
  decide +kernel

theorem conflicting_square_classes {c d u v k : ℚ} (hu : u≠0) (hd : d≠0) (hk : k≠0)
    (h : ¬ IsSquare (c/d)) (hu' : IsSquare (k*c*u^2)) (hv' : IsSquare (k*d*v^2)) (hv : v≠0) : False := by
  apply h
  have hs := (hu'.div hv').mul (IsSquare.sq (v/u))
  have eq : (k*c*u^2)/(k*d*v^2)*(v/u)^2=c/d := by field_simp [hu,hd,hk,hv]
  exact eq ▸ hs

private def forms (i : Fin 4) : Fin 3 → Fin 3 → ℚ :=
  ![![![9,-6,1],![15,6,-1],![-12,0,-4]],
    ![![6,-12,8],![-6,12,-4],![-3,0,4]],
    ![![4,-4,10],![-1,10,-7],![-4,4,8]],
    ![![18,-36,50],![-15,54,-23],![-15,6,25]]] i

private def quad (a b c s t : ℚ) : ℚ := a*s^2+b*s*t+c*t^2
private def qeval (f : Fin 3 → ℚ) (s t : ℚ) : ℚ := quad (f 0) (f 1) (f 2) s t

theorem conflicting_pairs (s t : ℚ) :
    let M (i : Fin 4) := qeval (forms i 0) s t
    let A (i : Fin 4) := qeval (forms i 1) s t
    let B (i : Fin 4) := qeval (forms i 2) s t
    M 0=(3*s-t)^2 ∧ M 0+B 0= -3*(s+t)^2 ∧
    M 1+A 1=(2*t)^2 ∧ M 1-A 1=3*(2*(s-t))^2 ∧
    M 2+B 2=2*(3*t)^2 ∧ M 2-A 2-B 2=(3*(s-t))^2 ∧
    M 3+A 3=3*(s+3*t)^2 ∧ M 3+A 3-B 3=2*(3*s+t)^2 ∧
    ¬ IsSquare (-3:ℚ) ∧ ¬ IsSquare (3:ℚ) ∧
    ¬ IsSquare (2:ℚ) ∧ ¬ IsSquare (3/2:ℚ) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by decide +kernel⟩
  · change quad 9 (-6) 1 s t = _
    unfold quad
    ring
  · change quad 9 (-6) 1 s t+quad (-12) 0 (-4) s t = _
    unfold quad
    ring
  · change quad 6 (-12) 8 s t+quad (-6) 12 (-4) s t = _
    unfold quad
    ring
  · change quad 6 (-12) 8 s t-quad (-6) 12 (-4) s t = _
    unfold quad
    ring
  · change quad 4 (-4) 10 s t+quad (-4) 4 8 s t = _
    unfold quad
    ring
  · change quad 4 (-4) 10 s t-quad (-1) 10 (-7) s t-quad (-4) 4 8 s t = _
    unfold quad
    ring
  · change quad 18 (-36) 50 s t+quad (-15) 54 (-23) s t = _
    unfold quad
    ring
  · change quad 18 (-36) 50 s t+quad (-15) 54 (-23) s t-quad (-15) 6 25 s t = _
    unfold quad
    ring

theorem discriminant_identity (p q r : ℚ) :
    (2*(q*r-p*(p+q+r)))^2-4*(p+r)^2*(p+q)^2= -16*p*q*r*(p+q+r) := by
  ring

private def affineDet (i j k : Fin 9) : ℤ :=
  let (a,b) := labels i
  let (c,d) := labels j
  let (e,f) := labels k
  (c-a)*(f-b)-(d-b)*(e-a)

private def seedValue (i : Fin 9) : ℤ :=
  180625-41496*(labels i).1+138600*(labels i).2

private abbrev Quad := Fin 9 × Fin 9 × Fin 9 × Fin 9

private def quadruples : Finset Quad := Finset.univ.filter fun q =>
  let (i,j,k,l) := q
  i<j ∧ j<k ∧ k<l ∧ affineDet i j k≠0 ∧ affineDet i j l≠0 ∧
    affineDet i k l≠0 ∧ affineDet j k l≠0

private def weights (q : Quad) : ℤ × ℤ × ℤ × ℤ :=
  let (i,j,k,l) := q
  (affineDet l j k*seedValue i,affineDet i l k*seedValue j,
    affineDet i j l*seedValue k,affineDet i j k*seedValue l)

private def admissible : Finset Quad := quadruples.filter fun q =>
  let (p,q,r,s) := weights q
  IsSquare ((-p*q*r*s : ℤ) : ℚ)

set_option maxHeartbeats 0 in
theorem four_tangent_seed_arithmetic :
    quadruples.card=78 ∧ admissible.card=14 ∧
    (admissible.filter (fun v =>
      let (p,q,r,s) := weights v
      p+q+r=s ∧ p+q≠0 ∧ p+r≠0 ∧ q+r≠0)).card=14 ∧
    (admissible.filter (fun v =>
      let (i,j,k,l) := v
      IsSquare (seedValue i : ℚ) ∧ IsSquare (seedValue j : ℚ) ∧
      IsSquare (seedValue k : ℚ) ∧ IsSquare (seedValue l : ℚ))).card=14 := by
  unfold quadruples admissible weights seedValue affineDet labels
  decide +kernel

private def chosenDual : Fin 6 → ℤ := ![113288,223197,-223197,-559682,503038,-559682]

private def onConic (D : Fin 6 → ℤ) (M A B : ℤ) : Prop :=
  (D 3*D 5-(D 4)^2)*M^2+(D 0*D 5-(D 2)^2)*A^2+(D 0*D 3-(D 1)^2)*B^2+
  2*(D 2*D 4-D 1*D 5)*M*A+2*(D 1*D 4-D 2*D 3)*M*B+
  2*(D 1*D 2-D 0*D 4)*A*B=0

private def chosenForms : Fin 3 → Fin 3 → ℚ :=
  ![![6319206122713344,-20209832229098400,20450751787515625],
    ![2497922747873280,18241486009790400,-20340897806250000],
    ![-8343264238848000,-3504576084609600,15692590714185000]]

def bestGrid : Fin 3 → Fin 3 → ℤ :=
  ![![149051400618920108599538329,86581215259331096104624321,333829705569361758400339225],
    ![374599078766312637502301521,189820773815870987701500625,5042468865429337900699729],
    ![45811842062380217002662025,293060332372410879298376929,230590147012821866803462921]]

theorem best_control :
    let τ : ℚ := -7926284/49268333785275
    let slope := (746888999:ℚ)/4290651288/(2*425)+τ
    let s := slope^2-32721202860025/662748785107778121984
    let t := (746888999:ℚ)/4290651288-2*425*slope
    let u := 2914075*s
    let v := 3202752*s+t
    let f (i : Fin 3) := qeval (chosenForms i) u v
    let e : ℤ := 13777546001225
    let A := bestGrid 0 0-e^2
    let B := bestGrid 0 2-e^2
    det chosenDual≠0 ∧
    (Finset.univ.filter (fun i : Fin 9 => atDual chosenDual (labels i).1 (labels i).2=0)) =
      ({0,3,7,8} : Finset (Fin 9)) ∧
    onConic chosenDual 180625 (-41496) 138600 ∧ onConic chosenDual (e^2) A B ∧
    0 < f 0 ∧ IsSquare (f 0) ∧
    f 1/f 0=(A:ℚ)/(e:ℚ)^2 ∧ f 2/f 0=(B:ℚ)/(e:ℚ)^2 ∧
    |(A:ℚ)/(e:ℚ)^2| < 41496/180625 ∧
    (∀ i j, bestGrid i j=MagicSquareCenter.grid (e^2) A B i j) ∧
    MagicSquareCenter.Lines bestGrid 569462321447612963104501875 ∧
    (∀ i j, 0<bestGrid i j) ∧ Function.Injective2 bestGrid ∧
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p => IsSquare (bestGrid p.1 p.2 : ℚ))).card=6 := by
  unfold chosenDual onConic det atDual labels chosenForms qeval quad bestGrid
    MagicSquareCenter.grid MagicSquareCenter.Lines Function.Injective2
  decide +kernel

#print axioms five_tangent_arithmetic
#print axioms conflicting_square_classes
#print axioms conflicting_pairs
#print axioms discriminant_identity
#print axioms four_tangent_seed_arithmetic
#print axioms best_control

end MagicSquares.Witness.TangentConic
