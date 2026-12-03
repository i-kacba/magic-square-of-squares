import MagicSquareResearch.ThreePrimeCubedContentCoupledSigns

/-! A local model for the all-three-markers edge, with the actual profile
words and one sign vector. The local norm identities hold at both moduli.
The two equalities over the integers fail. -/
namespace ThreePrimeResidual.CubedContent.Coupled
open Physical Physical.Binary.ThreeBlock

def residueGenerators : Fin 3 → G :=
  ![⟨8765792,68046001⟩,⟨44001590,31674285⟩,⟨66909617,38760307⟩]

def residuePrimes : Fin 3 → ℕ := ![41,73,113]

def residueWord (j : Fin 4) : G :=
  fullWord residueGenerators exponents (profile 20 210 212 j)

def residueOffsets : Fin 4 → ℤ :=
  signedOffsets residueWord ![false,false,false,true]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem residue_countermodel :
    (∀ i, (residuePrimes i).Prime ∧ residuePrimes i % 4=1) ∧
    (∀ i, (normZ (residueGenerators i):ZMod (73^2))=(residuePrimes i:ZMod (73^2))) ∧
    (∀ i, (normZ (residueGenerators i):ZMod (113^2))=(residuePrimes i:ZMod (113^2))) ∧
    (∀ s : Fin 2,
      let m := (![73,113] s:ℕ)^2
      ((residueOffsets 2-residueOffsets 0-residueOffsets 1):ZMod m)=0 ∧
      ((residueOffsets 3-residueOffsets 0+residueOffsets 1):ZMod m)=0 ∧
      (∀ j, (residueOffsets j:ZMod m)=0 ↔ j=2)) ∧
    residueOffsets 2 ≠ residueOffsets 0+residueOffsets 1 ∧
    residueOffsets 3 ≠ residueOffsets 0-residueOffsets 1 := by
  decide +kernel

#print axioms residue_countermodel
end ThreePrimeResidual.CubedContent.Coupled
