import Mathlib

/-! Two factored fixtures for the four-phase character. The kernels compute
only the displayed conjugation choices, with no search over centers. -/

namespace GlobalQuartet.Controls

private def p : GaussianInt := ⟨2,1⟩
private def q : GaussianInt := ⟨3,2⟩
private def r : GaussianInt := ⟨5,2⟩
private def s : GaussianInt := ⟨6,1⟩

def threeBlocks : Fin 4 → GaussianInt :=
  ![p*q*r, p*star q*star r, p*q*star r, p*star q*r]

def fourBlocks : Fin 4 → GaussianInt :=
  ![p*q*r*s, p*star q*r*star s, p*q*star r*star s, p*star q*star r*s]

private def phase (v : Fin 4 → GaussianInt) (j : Fin 4) := (v j)^4
private def offset (v : Fin 4 → GaussianInt) (j : Fin 4) := (phase v j).im

/-- Each column gives two nonzero integer roots at the same center, with an
offset coprime to that center. All four absolute offsets are distinct. -/
def ExactPairs (e : ℕ) (v : Fin 4 → GaussianInt) : Prop :=
  (∀ j, let h := (v j)^2
    let d := offset v j
    (v j).norm.natAbs=e ∧
    (h.re+h.im)^2=(e:ℤ)^2+d ∧ (h.re-h.im)^2=(e:ℤ)^2-d ∧
    h.re+h.im≠0 ∧ h.re-h.im≠0 ∧ d≠0 ∧ d.natAbs.Coprime e) ∧
    (∀ i j, i ≠ j → |offset v i| ≠ |offset v j|)

private def layoutMisses (v : Fin 4 → GaussianInt) : Prop :=
  offset v 0+offset v 1 ≠ offset v 2 ∧ offset v 0-offset v 1 ≠ offset v 3

private def realProduct (v : Fin 4 → GaussianInt) (i j : Fin 4) (sign : Bool) : ℤ :=
  let X := phase v i
  let Y := phase v j
  if sign then (X*Y).re else (X*star Y).re

theorem three_block_rectangle :
    ExactPairs 1885 threeBlocks ∧
    phase threeBlocks 0 * phase threeBlocks 1 = phase threeBlocks 2 * phase threeBlocks 3 ∧
    layoutMisses threeBlocks := by
  unfold ExactPairs layoutMisses
  decide +kernel

/-- Prime-to-center offsets and extremal conjugation choices at four
split primes do not force the four-term signed multiplicative character. -/
theorem four_block_hadamard :
    ExactPairs 69745 fourBlocks ∧ layoutMisses fourBlocks ∧
    ∀ x y : Bool, |realProduct fourBlocks 0 1 x| ≠ |realProduct fourBlocks 2 3 y| := by
  unfold ExactPairs layoutMisses
  decide +kernel

#print axioms three_block_rectangle
#print axioms four_block_hadamard

end GlobalQuartet.Controls
