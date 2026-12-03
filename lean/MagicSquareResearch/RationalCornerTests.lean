import MagicSquareResearch.EuclideanCriterion
import MagicSquareResearch.NoncongruentAxis

/-! A two-parameter square test over the rationals. -/
namespace MagicSquareRationalParameters
open MagicSquareCircleAxis

def Tests {R : Type*} [CommRing R] (M A B : R) : Prop :=
  A ≠ 0 ∧ B ≠ 0 ∧ IsSquare M ∧ Pair M A ∧ Pair M B

def Parameters {R : Type*} [CommRing R] (m n r s : R) : Prop :=
  Tests ((m^2+n^2)*(r^2+s^2)) ((m^2-n^2)*(2*r*s)) ((2*m*n)*(r^2-s^2))

theorem cast_parameters (m n r s : ℤ) :
    Parameters (m:ℚ) (n:ℚ) (r:ℚ) (s:ℚ) ↔ Parameters m n r s := by
  unfold Parameters Tests Pair
  norm_cast

private theorem scale_tests {M A B k : ℚ} (hk : k ≠ 0) :
    Tests (M*k^2) (A*k^2) (B*k^2) ↔ Tests M A B := by
  have sq : IsSquare (k^2) := (isSquare_iff_exists_sq _).mpr ⟨k,rfl⟩
  have scale (x : ℚ) : IsSquare (x*k^2) ↔ IsSquare x :=
    ⟨fun h => by simpa [hk] using h.div sq,fun h => h.mul sq⟩
  simp [Tests,Pair,←add_mul,←sub_mul,scale,hk]

theorem normalize {m n r s : ℚ} (hn : n ≠ 0) (hs : s ≠ 0) :
    Parameters m n r s ↔ Parameters (m/n) 1 (r/s) 1 := by
  unfold Parameters
  rw [←scale_tests (M:=((m/n)^2+1^2)*((r/s)^2+1^2)) (k:=n*s) (mul_ne_zero hn hs)]
  field_simp

theorem official_iff_two_parameters :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ x y : ℚ, Tests ((x^2+1)*(y^2+1)) ((x^2-1)*(2*y)) ((2*x)*(y^2-1)) := by
  rw [MagicSquareEuclidean.official_iff_euclidean]
  constructor
  · rintro ⟨m,n,r,s,h⟩
    change Parameters m n r s at h
    have q := (cast_parameters m n r s).mpr h
    have hn : (n:ℚ) ≠ 0 := by
      intro hz
      exact q.2.1 (by simp [hz])
    have hs : (s:ℚ) ≠ 0 := by
      intro hz
      exact q.1 (by simp [hz])
    exact ⟨_,_,by simpa [Parameters] using (normalize hn hs).mp q⟩
  · rintro ⟨x,y,h⟩
    have hp : Parameters x 1 y 1 := by simpa [Parameters] using h
    have n : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have s : (y.den:ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    have q := (normalize (m:=(x.num:ℚ)) (r:=(y.num:ℚ)) n s).mpr
      (by simpa only [Rat.num_div_den] using hp)
    refine ⟨x.num,x.den,y.num,y.den,(cast_parameters ..).mp ?_⟩
    simpa using q

open MagicSquareCircleHeight MagicSquareCollisions

theorem official_iff_two_triangle_pairs :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (e : ℕ) (T S : Triangle), e^2=T.h*S.h ∧ T.a*S.a≠0 ∧ T.b*S.b≠0 ∧
        Pair ((e:ℤ)^2) (T.a*S.a) ∧ Pair ((e:ℤ)^2) (T.b*S.b) := by
  constructor
  · intro h
    obtain ⟨e,T,S,_,eq,ha,hb,_,ac,bd⟩ := official_iff_four_corner_tests.mp h
    exact ⟨e,T,S,eq,ha,hb,ac,bd⟩
  · rintro ⟨e,T,S,eq,ha,hb,ac,bd⟩
    have ep : 0 < e^2 := eq ▸ Nat.mul_pos T.pos S.pos
    have he : 0 < e := Nat.pos_of_ne_zero (fun hz => by simp [hz] at ep)
    have pos := MagicSquareNoncongruentAxis.grid_pos_of_corner_pair T S eq ha ac
    exact official_iff_four_corner_tests.mpr ⟨e,T,S,he,eq,ha,hb,(grid_positive_iff ..).mp pos,ac,bd⟩

#print axioms official_iff_two_triangle_pairs
#print axioms official_iff_two_parameters
end MagicSquareRationalParameters
