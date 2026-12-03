import MagicSquareResearch.ThreePrimeBinaryVectors
import MagicSquareResearch.ThreePrimeBinaryLookup

/-! Kernel-checked witnesses for the 28 physical switching classes. -/
namespace ThreePrimeResidual.Physical.Binary

def rowPerm (h : Fin 6) : Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] h
def namedDigit (n : Fin 28) (j : Fin 4) (i : Fin 3) : Digit :=
  match (names[n.val]!).toList[5*i.val+j.val]? with
  | some '0' => 0
  | some '1' => 2
  | _ => 1
def named (n : Fin 28) (h : Fin 24) : Matrix3 := fun j i =>
  let t := namedDigit n j (rowPerm ⟨h.val/4,by omega⟩ i)
  if axis ⟨h.val%4,by omega⟩ i then t else complement t

def NamedOrbit (w : Fin 4 → K) :=
  ∃ (n : Fin 28) (h : Fin 24), signature w=signature (fun j => index (named n h j))

def balancedMask (k : K) : Nat :=
  (if unpack k 0=1 then 1 else 0)+(if unpack k 1=1 then 2 else 0)+(if unpack k 2=1 then 4 else 0)

def orientationMask (k : K) : Nat :=
  (if compatible 0 (unpack k) then 1 else 0)+(if compatible 1 (unpack k) then 2 else 0)+
  (if compatible 2 (unpack k) then 4 else 0)+(if compatible 3 (unpack k) then 8 else 0)

/-- Boolean shorthand for the shape, star, nonzero, distinctness and four triangle tests. -/
def accepted (a b c d : K) : Bool := Id.run do
  if a=0 ∨ b=0 ∨ c=0 ∨ d=0 ∨ a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d then return false
  let A := balancedMask a
  let B := balancedMask b
  let C := balancedMask c
  let D := balancedMask d
  if A+B+C+D=0 ∨ (A &&& B)≠0 ∨ (A &&& C)≠0 ∨ (A &&& D)≠0 ∨
      (B &&& C)≠0 ∨ (B &&& D)≠0 ∨ (C &&& D)≠0 then return false
  let X := orientationMask a
  let Y := orientationMask b
  let Z := orientationMask c
  let W := orientationMask d
  return decide ((X &&& Y &&& Z)=0 ∧ (X &&& Y &&& W)=0 ∧ (X &&& Z &&& W)=0 ∧ (Y &&& Z &&& W)=0)

def lookup (key : Nat × Nat) :=
  (hints[key.1]!).lookup key.2

private def reads (i : Nat) (e : Nat × Nat) :=
  let n : Fin 28 := ⟨(e.2/24)%28,by omega⟩
  let h : Fin 24 := ⟨e.2%24,by omega⟩
  decide ((i,e.1)=signature (fun j => index (named n h j)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : ∀ i : Fin 196, (hints[i.val]!).all (reads i.val)=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covers : ∀ a b c d : K, accepted a b c d=true →
    (lookup (pairKey a b,pairKey c d)).isSome=true := by
  intro a
  fin_cases a <;> decide +kernel

theorem orbit_complete (w : Fin 4 → K) (H : accepted (w 0) (w 1) (w 2) (w 3)=true) :
    NamedOrbit w := by
  have hit := covers _ _ _ _ H
  let i := pairKey (w 0) (w 1)
  let j := pairKey (w 2) (w 3)
  change ((hints[i]!).lookup j).isSome=true at hit
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨l,r,split,_⟩ := List.lookup_eq_some_iff.mp hk
  have mem : (j,k)∈hints[i]! := by rw [split]; simp
  have bound : i<196 := by
    dsimp [i,pairKey]
    have := (min (w 0) (w 1)).isLt
    have := (max (w 0) (w 1)).isLt
    omega
  have read := List.all_eq_true.mp (table ⟨i,bound⟩) (j,k) mem
  exact ⟨_,_,of_decide_eq_true read⟩

#print axioms orbit_complete
end ThreePrimeResidual.Physical.Binary
