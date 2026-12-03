import MagicSquareResearch.Center
import MagicSquareResearch.EdgeDescent

/-! Exact integer certificate for the official target with three edge products. -/

namespace MagicSquareEdgeCriterion

open MagicSquareCenter MagicSquareEdgeDescent

def Tests (m a b : ℤ) : Prop :=
  PositiveSquare (m-a) ∧ PositiveSquare (m+a) ∧ PositiveSquare (m-b) ∧ PositiveSquare (m+b) ∧
  IsSquare ((m-a-b)*(m-a+b)) ∧ IsSquare ((m+a-b)*(m+a+b)) ∧ IsSquare ((m-a-b)*(m+a-b))

private theorem sq_cell {z : ℤ} (e : PositiveSquare z) : IsSquare z := by
  obtain ⟨_,n,hn⟩ := e
  exact ⟨n,by simpa [pow_two] using hn⟩

theorem positive_squares_of_tests {e : ℕ} (he : 0 < e) {a b : ℤ}
    (hp : ∀ i j, 0 < grid ((e:ℤ)^2) a b i j) (tests : Tests ((e:ℤ)^2) a b) :
    ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j) := by
  let m := (e:ℤ)^2
  obtain ⟨c0,c1,c2,c3,h1,h2,h3⟩ := tests
  change PositiveSquare (m-a) at c0
  change PositiveSquare (m+a) at c1
  change PositiveSquare (m-b) at c2
  change PositiveSquare (m+b) at c3
  let N (z : ℤ) : ℚ := z/(m:ℚ)
  have mp : 0 < (m:ℚ) := by dsimp [m]; positivity
  have sm : IsSquare (m:ℚ) := ⟨e,by simp [m,pow_two]⟩
  have ns {z : ℤ} (h : PositiveSquare z) : IsSquare (N z) :=
    (Rat.isSquare_intCast_iff.mpr (sq_cell h)).div sm
  have nprod {z w : ℤ} (h : IsSquare (z*w)) : IsSquare (N z*N w) := by
    have hh := (Rat.isSquare_intCast_iff.mpr h).div (sm.mul sm)
    simpa [N,div_mul_div_comm] using hh
  have pA : 0 < N (m-a-b) := div_pos (by exact_mod_cast (show 0 < m-a-b by simpa [grid] using hp 0 1)) mp
  have pC : 0 < N (m+a-b) := div_pos (by exact_mod_cast (show 0 < m+a-b by simpa [grid] using hp 1 2)) mp
  have means (i j k : ℤ) (eq : i+j=2*k) : (N i+N j)/2=N k := by
    have eq' : (i:ℚ)+j=2*k := by exact_mod_cast eq
    unfold N
    field_simp [mp.ne']
    linear_combination eq'
  have lift := (three_products_iff (A:=N (m-a-b)) (B:=N (m-a+b)) (C:=N (m+a-b)) (D:=N (m+a+b))
    pA pC (by unfold N; push_cast; field_simp [mp.ne']; ring)
    (by unfold N; push_cast; field_simp [mp.ne']; ring)
    (by rw [means _ _ (m-a) (by ring)]; exact ns c0)
    (by rw [means _ _ (m+a) (by ring)]; exact ns c1)
    (by rw [means _ _ (m-b) (by ring)]; exact ns c2)
    (by rw [means _ _ (m+b) (by ring)]; exact ns c3)).mp
    ⟨nprod h1,nprod h2,nprod h3⟩
  have back {z : ℤ} (pos : 0 < z) (sq : IsSquare (N z)) : PositiveSquare z := by
    have q : IsSquare (z:ℚ) := by simpa [N,mp.ne'] using sq.mul sm
    obtain ⟨r,hr⟩ := (Rat.isSquare_intCast_iff.mp q).exists_sq
    exact ⟨pos,r.natAbs,by simpa using hr⟩
  have e0 := back (show 0 < m-a-b by simpa [grid] using hp 0 1) lift.1
  have e1 := back (show 0 < m-a+b by simpa [grid] using hp 1 0) lift.2.1
  have e2 := back (show 0 < m+a-b by simpa [grid] using hp 1 2) lift.2.2.1
  have e3 := back (show 0 < m+a+b by simpa [grid] using hp 2 1) lift.2.2.2
  have center : PositiveSquare m := ⟨by dsimp [m]; positivity,e,rfl⟩
  intro i j
  change PositiveSquare (grid m a b i j)
  fin_cases i <;> fin_cases j <;> simp [grid] <;> assumption

theorem official_iff_three_products :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (e : ℕ) (a b : ℤ), 0 < e ∧ (grid ((e:ℤ)^2) a b).Injective2 ∧
      (∀ i j, 0 < grid ((e:ℤ)^2) a b i j) ∧ Tests ((e:ℤ)^2) a b := by
  rw [official_iff_centered]
  constructor
  · rintro ⟨e,a,b,he,inj,sq⟩
    let m := (e:ℤ)^2
    have edges (i j : Fin 3) := sq_cell (sq i j)
    refine ⟨e,a,b,he,inj,fun i j => (sq i j).1,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [grid] using sq 2 2
    · simpa [grid] using sq 0 0
    · simpa [grid] using sq 2 0
    · simpa [grid] using sq 0 2
    · simpa [grid] using (edges 0 1).mul (edges 1 0)
    · simpa [grid] using (edges 1 2).mul (edges 2 1)
    · simpa [grid] using (edges 0 1).mul (edges 1 2)
  · rintro ⟨e,a,b,he,inj,hp,t⟩
    exact ⟨e,a,b,he,inj,positive_squares_of_tests he hp t⟩

#print axioms official_iff_three_products

end MagicSquareEdgeCriterion

