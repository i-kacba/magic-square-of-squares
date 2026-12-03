import MagicSquareResearch.FourPrimeSquarefreeSquare

/-! Switching certificates for the four extreme columns. A key deletes the
first physical column and the first prime only after normalizing their signs. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
abbrev Signs := Fin 4 → Fin 4 → Bool
abbrev Key := Fin 8 × Fin 8 × Fin 8
def bits (k : Fin 8) : Fin 4 → Bool :=
  ![false,k.val.testBit 2,k.val.testBit 1,k.val.testBit 0]
def pack (a b c : Bool) : Fin 8 :=
  ⟨(if a then 4 else 0)+(if b then 2 else 0)+(if c then 1 else 0),by
    cases a <;> cases b <;> cases c <;> decide⟩
def decode (k : Key) : Signs := fun j => bits (![0,k.1,k.2.1,k.2.2] j)
def normal (U : Signs) : Signs := fun j i =>
  Bool.xor (Bool.xor (U j i) (U j 0)) (Bool.xor (U 0 i) (U 0 0))
def key (U : Signs) : Key :=
  let v (j : Fin 4) := pack (normal U j 1) (normal U j 2) (normal U j 3)
  (v 1,v 2,v 3)

theorem decode_key (U : Signs) : decode (key U)=normal U := by
  have E : ∀ a b c : Bool, bits (pack a b c)=![false,a,b,c] := by decide
  funext j i
  fin_cases j <;> fin_cases i <;> simp [key,decode,E,normal] <;> rfl

def named (n : Fin 5) : Signs := decode (![ (1,2,4),(1,2,5),(3,1,4),(3,1,5),(3,5,6) ] n)
def primes (t : Fin 24) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],
    ![0,1,3,2],
    ![0,2,1,3],
    ![0,2,3,1],
    ![0,3,1,2],
    ![0,3,2,1],
    ![1,0,2,3],
    ![1,0,3,2],
    ![1,2,0,3],
    ![1,2,3,0],
    ![1,3,0,2],
    ![1,3,2,0],
    ![2,0,1,3],
    ![2,0,3,1],
    ![2,1,0,3],
    ![2,1,3,0],
    ![2,3,0,1],
    ![2,3,1,0],
    ![3,0,1,2],
    ![3,0,2,1],
    ![3,1,0,2],
    ![3,1,2,0],
    ![3,2,0,1],
    ![3,2,1,0]] t
def cells (u : Fin 4) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,1,3,2],![1,0,2,3],![1,0,3,2]] u
def relabel (n : Fin 5) (t : Fin 24) (u : Fin 4) : Signs := fun j i =>
  named n (cells u j) (primes t i)

def Switched (U : Signs) (n : Fin 5) : Prop :=
  ∃ (t : Fin 24) (u : Fin 4) (r c : Fin 4 → Bool), ∀ j i,
    U j i = Bool.xor (relabel n t u j i) (Bool.xor (r i) (c j))

theorem permutations_valid :
    (∀ t, Function.Injective (primes t)) ∧ (∀ u, Function.Injective (cells u) ∧
    ∀ j, (cells u j).val<2 ↔ j.val<2) := by
  unfold Function.Injective
  decide +kernel

theorem permutations_complete (p c : Equiv.Perm (Fin 4))
    (pairs : ∀ j, (c j).val<2 ↔ j.val<2) :
    (∃ t, primes t=p) ∧ ∃ u, cells u=c := by
  have enum : ∀ a b c d : Fin 4, Function.Injective ![a,b,c,d] →
      ∃ t, primes t=![a,b,c,d] := by unfold Function.Injective; decide +kernel
  have pairEnum : ∀ a b c d : Fin 4, Function.Injective ![a,b,c,d] →
      (∀ j : Fin 4, (![a,b,c,d] j).val<2 ↔ j.val<2) → ∃ u, cells u=![a,b,c,d] := by
    unfold Function.Injective; decide +kernel
  have vec (f : Fin 4 → Fin 4) : ![f 0,f 1,f 2,f 3]=f := by funext j; fin_cases j <;> rfl
  constructor
  · simpa only [vec] using enum (p 0) (p 1) (p 2) (p 3) (by rw [vec]; exact p.injective)
  · simpa only [vec] using pairEnum (c 0) (c 1) (c 2) (c 3) (by rw [vec]; exact c.injective)
      (by rw [vec]; exact pairs)

def smat (U : Signs) : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of fun j i => (GlobalQuartet.signInt (U j i) : ZMod 3)

private def minor3 (A : Matrix (Fin 4) (Fin 4) (ZMod 3)) (b c d : Fin 4) :=
  A 1 b*(A 2 c*A 3 d-A 2 d*A 3 c)-A 1 c*(A 2 b*A 3 d-A 2 d*A 3 b)+
  A 1 d*(A 2 b*A 3 c-A 2 c*A 3 b)
def fastDet (U : Signs) :=
  let A := smat U
  A 0 0*minor3 A 1 2 3-A 0 1*minor3 A 0 2 3+A 0 2*minor3 A 0 1 3-A 0 3*minor3 A 0 1 2

theorem fastDet_spec (U : Signs) : fastDet U=(smat U).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  dsimp [fastDet,minor3,Matrix.submatrix]
  simp only [show ((1:Fin 4).succAbove (0:Fin 3))=0 from rfl,
    show ((1:Fin 4).succAbove (1:Fin 3))=2 from rfl,
    show ((1:Fin 4).succAbove (2:Fin 3))=3 from rfl,
    show ((2:Fin 4).succAbove (0:Fin 3))=0 from rfl,
    show ((2:Fin 4).succAbove (1:Fin 3))=1 from rfl,
    show ((2:Fin 4).succAbove (2:Fin 3))=3 from rfl,
    show ((3:Fin 4).succAbove (0:Fin 3))=0 from rfl,
    show ((3:Fin 4).succAbove (1:Fin 3))=1 from rfl,
    show ((3:Fin 4).succAbove (2:Fin 3))=2 from rfl]
  ring

private def hints : Array Nat := #[
  480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,
  480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,
  480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,
  480,480,480,480,480,480,480,480,480,480,480,480,9,107,147,49,480,480,480,480,105,11,51,145,
  480,480,8,104,480,480,155,57,480,480,106,10,480,480,59,153,480,480,146,50,154,58,480,480,
  480,480,48,144,56,152,480,480,480,480,480,480,480,480,480,480,480,480,480,480,13,151,111,53,
  480,480,480,480,480,480,480,480,480,480,480,480,109,55,15,149,480,12,480,108,480,159,480,61,
  480,150,480,54,158,480,62,480,480,110,480,14,480,63,480,157,480,52,480,148,60,480,156,480,
  480,480,480,480,480,480,480,480,480,480,480,480,287,294,318,281,480,480,480,480,283,316,292,285,
  480,480,480,480,480,480,480,480,480,286,282,480,480,378,382,480,480,295,317,480,379,480,479,381,
  480,319,293,480,383,478,480,377,480,280,284,480,480,380,376,480,480,480,480,480,480,480,480,480,
  480,480,21,163,480,480,119,65,480,20,480,167,480,116,480,69,480,162,166,480,480,66,70,480,
  480,480,480,480,480,480,480,480,480,480,117,67,480,480,23,161,480,118,480,71,480,22,480,165,
  480,64,68,480,480,160,164,480,480,480,480,480,480,480,480,480,480,480,279,306,480,480,330,269,
  480,278,480,366,270,480,374,480,480,307,367,480,329,480,471,373,480,480,271,328,480,480,304,277,
  480,480,480,480,480,480,480,480,480,331,375,470,305,480,480,365,480,268,480,372,276,480,364,480,
  480,480,480,480,480,480,480,480,480,480,274,362,266,370,480,480,480,275,480,310,480,334,480,265,
  480,363,311,480,333,467,480,369,480,267,480,332,480,308,480,273,480,371,335,466,309,480,480,361,
  480,480,480,480,480,480,480,480,480,480,264,368,272,360,480,480,480,480,480,480,480,480,480,480,
  480,480,77,187,89,175,480,480,480,76,480,191,93,480,172,480,480,186,190,480,480,94,90,480,
  480,88,92,480,480,188,184,480,480,174,480,95,189,480,78,480,480,480,173,91,185,79,480,480,
  480,480,480,480,480,480,480,480]
def hint (k : Key) := hints[64*k.1.val+8*k.2.1.val+k.2.2.val]!
def classOf (k : Key) : Fin 5 := ⟨(hint k/96)%5,by omega⟩
def primeOrder (k : Key) : Fin 24 := ⟨(hint k/4)%24,by omega⟩
def cellOrder (k : Key) : Fin 4 := ⟨hint k%4,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem routes : ∀ a b c : Fin 8, let k : Key := (a,b,c)
    fastDet (decode k)≠0 →
    key (relabel (classOf k) (primeOrder k) (cellOrder k))=k := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem readback : ∀ n t u, classOf (key (relabel n t u))=n ∧ fastDet (relabel n t u)≠0 := by
  intro n
  fin_cases n <;> decide +kernel

#print axioms routes
#print axioms readback
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
