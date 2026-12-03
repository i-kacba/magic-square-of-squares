import MagicSquareResearch.CircleHeight
import Mathlib.NumberTheory.PythagoreanTriples

/-! The two legs of a primitive triangle determine exact square classes
for the sums and differences with its hypotenuse. -/
namespace MagicSquareCircleAxis
open MagicSquareCircleHeight

def Pair {R : Type*} [Ring R] (h t : R) : Prop := IsSquare (h+t) ∧ IsSquare (h-t)

theorem euclid (T : Triangle) : ∃ m n : ℤ, (T.h:ℤ)=m^2+n^2 ∧
    ((T.a=m^2-n^2 ∧ T.b=2*m*n) ∨ (T.b=m^2-n^2 ∧ T.a=2*m*n)) := by
  have circ : PythagoreanTriple T.a T.b T.h := by simpa [PythagoreanTriple,pow_two] using T.circle
  have cop : Nat.Coprime T.a.natAbs T.b.natAbs := by
    apply Nat.coprime_of_dvd'
    intro p hp a b
    exact False.elim (T.primitive p hp ⟨Int.natCast_dvd.mpr a,Int.natCast_dvd.mpr b⟩)
  obtain ⟨m,n,legs,sign,_⟩ := PythagoreanTriple.coprime_classification.mp ⟨circ,cop.gcd_eq_one⟩
  have eq : (T.h:ℤ)=m^2+n^2 := by
    rcases sign with h | h
    · exact h
    · have hp : (0:ℤ)<T.h := by exact_mod_cast T.pos
      nlinarith [sq_nonneg m,sq_nonneg n]
  exact ⟨m,n,eq,legs.imp id And.symm⟩

private theorem classes (m n : ℤ) :
    Pair (m^2+n^2) (2*m*n) ∧ Pair (2*(m^2+n^2)) (2*(m^2-n^2)) := by
  exact ⟨⟨⟨m+n,by ring⟩,⟨m-n,by ring⟩⟩,⟨⟨2*m,by ring⟩,⟨2*n,by ring⟩⟩⟩

theorem axis_classes (T : Triangle) :
    (Pair (T.h:ℤ) T.a ∧ Pair (2*(T.h:ℤ)) (2*T.b)) ∨
    (Pair (T.h:ℤ) T.b ∧ Pair (2*(T.h:ℤ)) (2*T.a)) := by
  obtain ⟨m,n,h,leg|leg⟩ := euclid T
  · exact Or.inr (by rw [h,leg.1,leg.2]; exact classes m n)
  · exact Or.inl (by rw [h,leg.1,leg.2]; exact classes m n)

/-- A pair of hypotenuses with square product transfers the square
classes of either second leg to rational tests using the first hypotenuse. -/
theorem normalized_classes (T S : Triangle) {e : ℕ} (he : e^2=T.h*S.h) :
    let z := (S.a:ℚ)/S.h
    let w := (S.b:ℚ)/S.h
    let H : ℚ := T.h
    (Pair H (H*z) ∧ Pair (2*H) (2*H*w)) ∨
    (Pair H (H*w) ∧ Pair (2*H) (2*H*z)) := by
  have hn : (S.h:ℚ) ≠ 0 := by exact_mod_cast S.pos.ne'
  have eq : (e:ℚ)^2=(T.h:ℚ)*S.h := by exact_mod_cast he
  have scale (k t : ℤ) (c : Pair (k*(S.h:ℤ)) (k*t)) :
      Pair ((k:ℚ)*T.h) ((k:ℚ)*T.h*((t:ℚ)/S.h)) := by
    have one (i : ℤ) (hi : IsSquare i) (q : ℚ) (hq : q=(e:ℚ)^2/(S.h:ℚ)^2*(i:ℚ)) : IsSquare q := by
      obtain ⟨r,er⟩ := hi
      refine ⟨(e:ℚ)/S.h*r,?_⟩
      rw [hq,er]; push_cast; ring
    constructor
    · apply one _ c.1
      push_cast; rw [eq]; field_simp
    · apply one _ c.2
      push_cast; rw [eq]; field_simp
  dsimp only
  rcases axis_classes S with h | h
  · left
    exact ⟨by simpa using scale 1 S.a (by simpa using h.1),by simpa using scale 2 S.b h.2⟩
  · right
    exact ⟨by simpa using scale 1 S.b (by simpa using h.1),by simpa using scale 2 S.a h.2⟩

#print axioms euclid
#print axioms axis_classes
#print axioms normalized_classes
end MagicSquareCircleAxis
