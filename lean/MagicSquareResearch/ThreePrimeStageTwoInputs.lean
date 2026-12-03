import MagicSquareResearch.ThreePrimeStageTwoEdge
import MagicSquareResearch.ThreePrimeStageTwoDivisor
import MagicSquareResearch.ThreePrimeStageTwoArithmetic

/-! Common inputs and bounds for the stage-two named layouts. -/
namespace ThreePrimeResidual.StageTwo

open Audit AuditStageOne Physical

structure PrimeWords where
  p : ℕ
  q : ℕ
  r : ℕ
  a : G
  b : G
  c : G
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  pq : p≠q
  pr : p≠r
  qr : q≠r
  p4 : p%4=1
  q4 : q%4=1
  r4 : r%4=1
  na : normZ a=p
  nb : normZ b=q
  nc : normZ c=r

namespace PrimeWords

variable (D : PrimeWords)

theorem po : D.p%2=1 := by have := D.p4; omega
theorem qo : D.q%2=1 := by have := D.q4; omega
theorem ro : D.r%2=1 := by have := D.r4; omega

private theorem floor {p : ℕ} (h : p.Prime) (h4 : p%4=1) : (5:ℤ)≤p := by
  have two := h.two_le
  have B : 5≤p := by omega
  exact_mod_cast B

theorem floor_p : (5:ℤ)≤D.p := floor D.hp D.p4
theorem floor_q : (5:ℤ)≤D.q := floor D.hq D.q4
theorem floor_r : (5:ℤ)≤D.r := floor D.hr D.r4

abbrev LayoutAt (name : String) := NamedLayout name D.a D.b D.c

private theorem k_le (o : Fin 4) : K o≤3 := by
  unfold K
  split <;> decide

theorem lq {name : String} (L : D.LayoutAt name) (o : Fin 4) (sign : Bool)
    (h : ∀ i : Fin 3, namedWeights name 1 (retained o i) = weight sign) :
    (D.p:ℤ)^2*(D.q:ℤ)^2 < 3*(D.r:ℤ)^2 :=
  (aligned_lower_quotient D.hp D.hq D.hr D.pq D.pr D.qr D.po D.qo D.ro D.na D.nb D.nc
    o sign false h L).trans_le (mul_le_mul_of_nonneg_right (k_le o) (sq_nonneg _))

theorem lr {name : String} (L : D.LayoutAt name) (o : Fin 4) (sign : Bool)
    (h : ∀ i : Fin 3, namedWeights name 2 (retained o i) = weight sign) :
    (D.p:ℤ)^2*(D.r:ℤ)^2 < 3*(D.q:ℤ)^2 :=
  (aligned_lower_quotient D.hp D.hq D.hr D.pq D.pr D.qr D.po D.qo D.ro D.na D.nb D.nc
    o sign true h L).trans_le (mul_le_mul_of_nonneg_right (k_le o) (sq_nonneg _))

theorem lp {name : String} (L : D.LayoutAt name) (o : Fin 4) (sign : Bool)
    (h : ∀ i : Fin 3, namedWeights name 0 (retained o i) = -2)
    (d : ∀ i : Fin 3, namedWeights name 1 (retained o i) = 0 ∨
      namedWeights name 1 (retained o i) = weight sign) :
    (D.p:ℤ)^4 < 3*(D.r:ℤ)^2 :=
  (aligned_first_quotient D.hp D.hq D.hr D.pq D.pr D.qr D.po D.qo D.ro D.na D.nb D.nc
    o sign h d L).trans_le (mul_le_mul_of_nonneg_right (k_le o) (sq_nonneg _))

theorem corner {name : String} (L : D.LayoutAt name) (i : Fin 3) (exc : Bool)
    (middle : -(AuditStageOne.block i:ℤ)<namedWeights name i (if exc then 1 else 0) ∧
      namedWeights name i (if exc then 1 else 0)<AuditStageOne.block i)
    (extreme : ∀ j : Fin 4, j ≠ (if exc then 1 else 0) →
      namedWeights name i j = -(AuditStageOne.block i:ℤ) ∨ namedWeights name i j = AuditStageOne.block i) :
    let s := if i=0 then D.p else if i=1 then D.q else D.r
    (s:ℤ)^(4*AuditStageOne.block i+8)<4*(restNorm D.p D.q D.r i)^2 :=
  named_corner_height name i exc D.hp D.hq D.hr D.pq D.pr D.qr D.po D.qo D.ro D.na D.nb D.nc middle extreme
    (named_offset_ne_zero name _ D.hp D.hq D.hr D.pq D.pr D.qr D.po D.na D.nb D.nc) L

abbrev edge {name : String} (L : D.LayoutAt name) (u v l k m n : ℕ) (sa sb : Bool)
    (different : 0 < m+n) (exception : namedWeights name 2 2=0 ∨ namedWeights name 2 3=0)
    (corners :
      let A := (star D.c)^2 * (D.a^u*(star D.a)^v) * (D.b^l*(star D.b)^k)
      let X := (side D.a sa)^m * (side D.b sb)^n
      let w := namedWord name D.a D.b D.c
      (w 0=A*X ∨ star (w 0)=A*X) ∧ (w 1=A*star X ∨ star (w 1)=A*star X)) :=
  r_edge_quotient D.hp D.hq D.hr D.pq D.pr D.qr D.po D.qo D.ro D.na D.nb D.nc
    u v l k m n sa sb different exception corners L

abbrev axis {name : String} (L : D.LayoutAt name)
    (columns :
      namedWord name D.a D.b D.c 0=(star D.a)^4*(D.b*star D.b)*(star D.c)^2 ∧
      namedWord name D.a D.b D.c 1=(star D.a)^4*(star D.b)^2*D.c^2 ∧
      namedWord name D.a D.b D.c 3=(star D.a)^4*(star D.b)^2*(D.c*star D.c)) :=
  balanced_divisor_height D.hp D.hq D.hr D.pq D.qr D.po D.qo D.ro D.na D.nb D.nc columns L

end PrimeWords
end ThreePrimeResidual.StageTwo

