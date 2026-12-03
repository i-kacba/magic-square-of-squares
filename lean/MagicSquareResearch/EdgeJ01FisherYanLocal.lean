import MagicSquareResearch.EdgeJ01FisherYanFunction

/-! Exact finite-place Hensel witnesses for the Fisher–Yan numerator. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan

private def coverToEtale : Mat6 :=
  !![0,1,0,0,0,0;
     (-1),0,0,0,0,0;
     0,0,(-1),(21/2),0,0;
     0,0,(1/10),(-1),0,0;
     0,0,0,0,(-1),20;
     0,0,0,0,(4/77),(-1)]
private def coverToPencil : Mat6 :=
  !![(-5/1936),(-1/3388),0,0,(-1/176),(5/44);
     (17/5451776),0,(-3/108416),(1/3872),(-1/45056),(49/123904);
     (-4389),0,(-813120/17),(8537760/17),(-1257795/17),(24972948/17);
     (-221/114487296),0,(5/162624),(-5/15488),(-17/315392),(131/123904);
     1155,0,(406560/17),(-4065600/17),(-139755/17),(2490180/17);
     (231/8),(-33/10),0,0,(2541/40),(-2541/2)]
private def mapDen : ℕ := 9731420160
private def pencilDen : ℕ := 17408187193098240

set_option maxHeartbeats 6000000 in
theorem map_and_denominators :
    ∀ i j : Fin 6, (basis0*coverToPencil) i j = coverToEtale i j ∧
      (coverToPencil i j).den ∣ mapDen ∧ (H0 i j).den ∣ pencilDen := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private def strip (p : ℕ) (n : ℤ) : ℕ → ℕ × ℤ
  | 0 => (0,n)
  | fuel+1 =>
      if n % (p : ℤ)=0 then
        let (e,u) := strip p (n/(p : ℤ)) fuel
        (e+1,u)
      else (0,n)

private def val (p : ℕ) (q : ℚ) : ℤ :=
  if q = 0 then 1000 else ((strip p q.num 250).1 : ℤ) - (strip p q.den 250).1

private abbrev unitIs (p modulus : ℕ) (q : ℚ) (u : ℤ) : Prop :=
  (strip p q.num 250).2 % (modulus : ℤ) =
    (u*(strip p q.den 250).2) % (modulus : ℤ)

private def equations (u : Fin 6 → ℚ) : List ℚ :=
  let x := u 0; let h := u 1; let y := u 2; let z := u 3; let m := u 4; let n := u 5
  [3*h^2+200*x^2-50*(y^2+6*y*z+105*z^2),
   40*h^2+2695*x^2-847*m^2-326095*n^2,
   5*(y^2+70*y*z+105*z^2)-847*m*n]

private def jac (u : Fin 6 → ℚ) : Matrix (Fin 3) (Fin 6) ℚ :=
  let x := u 0; let h := u 1; let y := u 2; let z := u 3; let m := u 4; let n := u 5
  !![400*x,6*h,-50*(2*y+6*z),-50*(6*y+210*z),0,0;
     5390*x,80*h,0,0,-1694*m,-652190*n;
     0,0,5*(2*y+70*z),5*(70*y+210*z),-847*n,-847*m]

private def det3 (M : Matrix (Fin 3) (Fin 3) ℚ) : ℚ :=
  M 0 0*(M 1 1*M 2 2-M 1 2*M 2 1)-M 0 1*(M 1 0*M 2 2-M 1 2*M 2 0)+
  M 0 2*(M 1 0*M 2 1-M 1 1*M 2 0)

private structure Place where
  p : ℕ
  old : Fin 6 → ℤ
  cols : Fin 3 → Fin 6
  d : ℤ
  precision : ℤ
  row : Fin 4
  b0 : Fin 4
  b1 : Fin 4
  minorVal : ℤ
  minorUnit : ℤ
  gammaVal : ℤ
  gammaUnit : ℤ
  denXVal : ℤ
  denBVal : ℤ
  denGVal : ℤ
  contribution : ℤ

private def places : List Place :=
[  ⟨2,![8204652213473187929113759492523699413151284289866133241,36960,1800519322160454502593680493735118028016169091880705721,11138491756073052902748773104961935500108120670794821951,7228481602959840989378766725184768696364560460027377363,5884708330687490604666352463305357366960524746181828772],![0,2,5],4,184,0,0,1,-28,7,4,1,42,204,84,0⟩,
  ⟨3,![673023040,1162256847,287478634,455555774,885318772,217343181],![0,2,3],0,19,0,0,1,-2,2,3,1,4,20,8,0⟩,
  ⟨5,![1081580932832,19073486323505,12832785029255,10893556147086,13444841031400,8080547480338],![0,1,4],2,20,2,0,1,2,1,0,4,3,14,6,0⟩,
  ⟨11,![51245092060050011782158833249240360508802496084914037625935,228761562390246506066453264733492693192365450838991802069351,115964447005804470842389835220427426106614662942790136463203,58998380280743139672175900518237477602797726824951320100082,158274448366421059135608329919272379101554085134336269812349,161713400641992912431769753147154653184556464602456398121403],![0,1,2],4,58,0,0,1,-8,7,4,1,12,60,24,0⟩,
  ⟨17,![2798753626128351,9904578032901317,8681706222111475,9762133054145963,5966787392359899,6948897330647195],![0,2,3],0,13,1,0,1,-2,15,-1,6,3,14,6,1⟩]

/-- Every checked inequality leaves enough precision for the three
equations, the chosen Kummer row, the minor and the numerator. -/
private def check (c : Place) : Bool :=
  let p := c.p
  let u : Fin 6 → ℚ := fun i => c.old i
  let v := coverToPencil.mulVec u
  let X := (skew v*skew (H0.mulVec v)) c.row
  let B := lambda X * H0 * (lambda X).transpose
  let t := B c.b0 c.b0*B c.b1 c.b1-B c.b0 c.b1*B c.b1 c.b0
  let g := gamma X
  let modulus := if p==2 then 8 else p
  let margin : ℤ := if p==2 then 3 else 1
  let xDen := (mapDen : ℚ)^2*(pencilDen : ℚ)
  let tDen := xDen^4*(pencilDen : ℚ)^2
  let gDen := xDen^2
  let known := c.precision-c.d
  decide (val p (det3 fun i j => jac u i (c.cols j)) = c.d ∧
    2*c.d < c.precision ∧
    val p xDen = c.denXVal ∧ val p tDen = c.denBVal ∧ val p gDen = c.denGVal ∧
    val p t = c.minorVal ∧ unitIs p modulus t c.minorUnit ∧
    val p g = c.gammaVal ∧ unitIs p modulus g c.gammaUnit ∧
    known-c.denBVal ≥ c.minorVal+margin ∧ known-c.denGVal ≥ c.gammaVal+margin ∧
    (if p==3 then (if c.gammaUnit==1 then 0 else 1) else c.gammaVal%2) =
      c.contribution) &&
    (equations u).all (fun e => decide (c.precision ≤ val p e)) &&
    (List.ofFn X).any (fun xi => decide (val p xi < known-c.denXVal))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 30000 in
theorem finite_local_certificates : places.all check = true := by
  unfold places
  decide +kernel

theorem minor_unit_squares :
    (-7 : ZMod 8) = 1 ∧ (-2 : ZMod 3) = 1 ∧
    (-1 : ZMod 5) = 9*1^2 ∧ (-7 : ZMod 11) = 9*3^2 ∧
    (-15 : ZMod 17) = 9*2^2 ∧
    ((-28 : ℤ)%2=0 ∧ (-2-2 : ℤ)%2=0 ∧ (2 : ℤ)%2=0 ∧
      (-8 : ℤ)%2=0 ∧ (-2 : ℤ)%2=0) := by
  decide +kernel

theorem finite_symbol_sum : (places.map Place.contribution).sum % 2 = 1 := by
  decide +kernel

theorem rank_one_from_obstruction {r s : ℕ} (dim : r+2+s=5)
    (hRank : 1 ≤ r) (hSha : 2 ≤ s) : r = 1 := by omega

/-- The arithmetic rank calculation composes with the existing disk
transport. The Selmer dimensions and the rank-one disk theorem are the
classical inputs proved in the accompanying notes. -/
theorem full_edge_from_classical_inputs {r s : ℕ} (dim : r+2+s=5)
    (hRank : 1 ≤ r) (hSha : 2 ≤ s)
    (disks : r = 1 → EdgeOtherJacobians.DiskUniqueness01)
    {v : ℚ} (hl : -25 < v) (hu : v < 25) (hs : SmoothEdge.SixSquares v) : v^2 = 576 := by
  exact EdgeOtherJacobians.edge_collision_of_disk01
    (disks (rank_one_from_obstruction dim hRank hSha)) hl hu hs

#print axioms map_and_denominators
#print axioms finite_local_certificates
#print axioms minor_unit_squares
#print axioms finite_symbol_sum
#print axioms rank_one_from_obstruction
#print axioms full_edge_from_classical_inputs

end MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan
