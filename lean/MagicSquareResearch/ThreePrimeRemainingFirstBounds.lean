import MagicSquareResearch.ThreePrimeContentCensus
import MagicSquareResearch.ThreePrimeStageTwoInputs
import MagicSquareResearch.ThreePrimeResidualAuditStageOneOpposite
import MagicSquareResearch.ThreePrimeResidualAuditStageOneFullRowEdges

/-! Oriented corner coordinates for the outstanding first-stage edge bounds. -/
namespace ThreePrimeResidual.RemainingFirst
open Audit AuditStageOne StageTwo ContentCensus

def switchLower (D : PrimeWords) : PrimeWords where
  p := D.p
  q := D.r
  r := D.q
  a := D.a
  b := D.c
  c := D.b
  hp := D.hp
  hq := D.hr
  hr := D.hq
  pq := D.pr
  pr := D.pq
  qr := D.qr.symm
  p4 := D.p4
  q4 := D.r4
  r4 := D.q4
  na := D.na
  nb := D.nc
  nc := D.nb

def LowerSwitch (name switched : String) : Prop :=
  ∀ j : Fin 4, namedWeights switched 0 j = namedWeights name 0 j ∧
    namedWeights switched 1 j = namedWeights name 2 j ∧
    namedWeights switched 2 j = namedWeights name 1 j

instance (name switched : String) : Decidable (LowerSwitch name switched) := by
  unfold LowerSwitch
  infer_instance

theorem switch_layout (D : PrimeWords) {name switched : String}
    (h : LowerSwitch name switched) (L : D.LayoutAt name) :
    (switchLower D).LayoutAt switched := by
  have E (j : Fin 4) : namedWord switched (switchLower D).a (switchLower D).b (switchLower D).c j =
      namedWord name D.a D.b D.c j := by
    simp only [switchLower,namedWord,(h j).1,(h j).2.1,(h j).2.2]
    ring
  change NamedLayout name D.a D.b D.c at L
  change NamedLayout switched (switchLower D).a (switchLower D).b (switchLower D).c
  simpa only [NamedLayout, E] using L

/-- An explicit factorization of the two corners after orienting their full
last-row factors towards the same Gaussian prime. -/
structure EdgePlan where
  aPlus : ℕ
  aMinus : ℕ
  bPlus : ℕ
  bMinus : ℕ
  aPower : ℕ
  bPower : ℕ
  aPositive : Bool
  bPositive : Bool
  flipLeft : Bool
  flipRight : Bool

private def extra (positive : Bool) (power : ℕ) : ℕ := if positive then power else 0

def WordPowers (name : String) (j : Fin 4) (flip : Bool) (u v l k : ℕ) : Prop :=
  sideExponent name 0 j flip false = u ∧ sideExponent name 0 j flip true = v ∧
    sideExponent name 1 j flip false = l ∧ sideExponent name 1 j flip true = k ∧
    sideExponent name 2 j flip false = 0 ∧ sideExponent name 2 j flip true = 2

def EdgePlan.Valid (e : EdgePlan) (name : String) : Prop :=
  (namedWeights name 2 2=0 ∨ namedWeights name 2 3=0) ∧
  0 < e.aPower+e.bPower ∧
  WordPowers name 0 e.flipLeft
    (e.aPlus+extra e.aPositive e.aPower) (e.aMinus+extra (!e.aPositive) e.aPower)
    (e.bPlus+extra e.bPositive e.bPower) (e.bMinus+extra (!e.bPositive) e.bPower) ∧
  WordPowers name 1 e.flipRight
    (e.aPlus+extra (!e.aPositive) e.aPower) (e.aMinus+extra e.aPositive e.aPower)
    (e.bPlus+extra (!e.bPositive) e.bPower) (e.bMinus+extra e.bPositive e.bPower)

instance (name : String) (e : EdgePlan) : Decidable (e.Valid name) := by
  unfold EdgePlan.Valid WordPowers
  infer_instance

private theorem to_powers (name : String) (j : Fin 4) (flip : Bool)
    (i : Fin 3) (z : G) :
    conjugate flip (factor z (AuditStageOne.block i) (namedWeights name i j)) =
      z^(sideExponent name i j flip false) * (star z)^(sideExponent name i j flip true) := by
  cases flip <;>
    simp [conjugate,sideExponent,FullPrime.signed,factor,sub_eq_add_neg,star_mul,star_pow,mul_comm]

private theorem oriented_mul (f : Bool) (x y : G) :
    conjugate f (x*y) = conjugate f x*conjugate f y := by
  cases f <;> simp [conjugate,star_mul,mul_comm]

private theorem corners_of_powers (D : PrimeWords) {name : String} {j : Fin 4}
    {f : Bool} {u v l k : ℕ} (H : WordPowers name j f u v l k) :
    conjugate f (namedWord name D.a D.b D.c j) =
      (D.a^u*(star D.a)^v)*(D.b^l*(star D.b)^k)*(star D.c)^2 := by
  obtain ⟨a₀,a₁,b₀,b₁,c₀,c₁⟩ := H
  have first : conjugate f (factor D.a 2 (namedWeights name 0 j)) =
      D.a^u*(star D.a)^v := by
    simpa only [show (↑(block 0) : ℤ) = 2 by decide, a₀, a₁] using to_powers name j f 0 D.a
  have middle : conjugate f (factor D.b 1 (namedWeights name 1 j)) =
      D.b^l*(star D.b)^k := by
    simpa only [show (↑(block 1) : ℤ) = 1 by decide, b₀, b₁] using to_powers name j f 1 D.b
  have last : conjugate f (factor D.c 1 (namedWeights name 2 j)) =
      (star D.c)^2 := by
    simpa only [show (↑(block 2) : ℤ) = 1 by decide, c₀, c₁, pow_zero, one_mul] using to_powers name j f 2 D.c
  simp only [namedWord, oriented_mul, first, middle, last]

theorem EdgePlan.atLast (e : EdgePlan) (D : PrimeWords) {name : String}
    (ok : e.Valid name) (L : D.LayoutAt name) :
    (D.r:ℤ)^4 < 2*(D.p:ℤ)^e.aPower*(D.q:ℤ)^e.bPower := by
  obtain ⟨exception,pos,left,right⟩ := ok
  have E0 := corners_of_powers D left
  have E1 := corners_of_powers D right
  let A := (star D.c)^2*(D.a^e.aPlus*(star D.a)^e.aMinus)*(D.b^e.bPlus*(star D.b)^e.bMinus)
  let X := (side D.a e.aPositive)^e.aPower*(side D.b e.bPositive)^e.bPower
  have orient0 : conjugate e.flipLeft (namedWord name D.a D.b D.c 0)=A*X := by
    rw [E0]
    cases e with
    | mk u v l k m n sa sb f g =>
      cases sa <;> cases sb <;> simp [A,X,extra,side,pow_add] <;> ring
  have orient1 : conjugate e.flipRight (namedWord name D.a D.b D.c 1)=A*star X := by
    rw [E1]
    cases e with
    | mk u v l k m n sa sb f g =>
      cases sa <;> cases sb <;> simp [A,X,extra,side,pow_add,star_mul,star_pow] <;> ring
  have choices (f : Bool) (z y : G) (H : conjugate f z=y) : z=y ∨ star z=y := by
    cases f
    · exact Or.inl H
    · exact Or.inr H
  exact D.edge L e.aPlus e.aMinus e.bPlus e.bMinus e.aPower e.bPower e.aPositive e.bPositive
    pos exception ⟨choices _ _ _ orient0,choices _ _ _ orient1⟩

theorem EdgePlan.atMiddle (e : EdgePlan) (D : PrimeWords) {name switched : String}
    (switch : LowerSwitch name switched) (ok : e.Valid switched) (L : D.LayoutAt name) :
    (D.q:ℤ)^4 < 2*(D.p:ℤ)^e.aPower*(D.r:ℤ)^e.bPower :=
  e.atLast (switchLower D) ok (switch_layout D switch L)

theorem opposite_from_first_corner (D : PrimeWords)
    (h : (D.p:ℤ)^16 < 4*((D.q:ℤ)^2*(D.r:ℤ)^2)^2) :
    (D.p:ℤ)^2 < (D.q:ℤ)*D.r := by
  have P := D.floor_p
  have Q := D.floor_q
  have R := D.floor_r
  apply corner_opposite (k:=2) (by linarith : (2:ℤ) ≤ D.p) (by positivity)
  rw [mul_pow]
  exact h

theorem opposite_from_first_edge (D : PrimeWords) {name switched : String}
    (switch : LowerSwitch name switched) (L : D.LayoutAt name)
    (p0 : namedWeights switched 0 0 = -2) (p1 : namedWeights switched 0 1 = -2)
    (p2 : namedWeights switched 0 2 = -1)
    (q0 : namedWeights switched 1 0 = -1) (q1 : namedWeights switched 1 1 = -1)
    (r0 : namedWeights switched 2 0 = 0) (r1 : namedWeights switched 2 1 = -1) :
    (D.p:ℤ)^2 < (D.q:ℤ)*D.r := by
  have h := Physical.efc_edge p0 p1 p2 q0 q1 r0 r1 D.hp D.hr D.hq D.pr D.pq
    D.po D.qo D.na D.nc D.nb (switch_layout D switch L)
  have Q := D.floor_q
  have R := D.floor_r
  have R2 : (1:ℤ) ≤ (D.r:ℤ)^2 := by
    simpa using pow_le_pow_left₀ (by decide : (0:ℤ)≤1) (by linarith : (1:ℤ)≤D.r) 2
  apply edge_two_opposite (by positivity) _ h
  have lower : (2:ℤ) * D.q ≤ (D.q:ℤ)^2 * (D.r:ℤ)^2 := by
    nlinarith only [mul_nonneg (show 0≤(D.q:ℤ) by positivity) (show 0≤(D.q:ℤ)-2 by omega),
      mul_nonneg (sq_nonneg (D.q:ℤ)) (show 0≤(D.r:ℤ)^2-1 by omega)]
  rwa [mul_pow]

#print axioms EdgePlan.atLast
#print axioms EdgePlan.atMiddle
#print axioms opposite_from_first_corner
#print axioms opposite_from_first_edge

end ThreePrimeResidual.RemainingFirst
