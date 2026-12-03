import MagicSquareResearch.GridCollisions

/-! Exact Euclidean parameters for the case with opposite even legs. -/
namespace MagicSquareEuclidean
open MagicSquareCenter MagicSquareCollisions MagicSquareCircleAxis MagicSquareCircleHeight

private theorem even_offset {e : ℕ} {a : ℤ} (pair : Pair ((e:ℤ)^2) a) : (2:ℤ) ∣ a := by
  obtain ⟨p,hp⟩ := pair.1.exists_sq
  obtain ⟨q,hq⟩ := pair.2.exists_sq
  have ep : (e:ZMod 4)^2+(a:ZMod 4)=(p:ZMod 4)^2 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod 4)) hp
  have eq : (e:ZMod 4)^2-(a:ZMod 4)=(q:ZMod 4)^2 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod 4)) hq
  have table : ∀ e a p q : ZMod 4, e^2+a=p^2 → e^2-a=q^2 → a=0 := by decide +kernel
  exact dvd_trans (by decide : (2:ℤ) ∣ 4) ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (table _ _ _ _ ep eq))

/-- The order of the triangles can be chosen so the even legs occur in opposite positions. -/
theorem opposite_parameters (T S : Triangle) {e : ℕ}
    (ac : Pair ((e:ℤ)^2) (T.a*S.a)) (bd : Pair ((e:ℤ)^2) (T.b*S.b)) :
    ∃ m n r s : ℤ,
      (T.h:ℤ)*S.h=(m^2+n^2)*(r^2+s^2) ∧
      T.a*S.a=(m^2-n^2)*(2*r*s) ∧ T.b*S.b=(2*m*n)*(r^2-s^2) := by
  obtain ⟨m,n,th,t⟩ := euclid T
  obtain ⟨r,s,sh,u⟩ := euclid S
  have primT := T.primitive 2 Nat.prime_two
  have primS := S.primitive 2 Nat.prime_two
  have even (m n : ℤ) : (2:ℤ) ∣ 2*m*n := ⟨m*n,by ring⟩
  have evenA := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_mul.mp (even_offset ac)
  have evenB := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_mul.mp (even_offset bd)
  rcases t with ⟨ta,tb⟩ | ⟨tb,ta⟩ <;> rcases u with ⟨sa,sb⟩ | ⟨sb,sa⟩
  · rcases evenA with h | h
    · exact (primT ⟨h,tb ▸ even m n⟩).elim
    · exact (primS ⟨h,sb ▸ even r s⟩).elim
  · exact ⟨m,n,r,s,by rw [th,sh],by rw [ta,sa],by rw [tb,sb]⟩
  · exact ⟨r,s,m,n,by rw [th,sh,mul_comm],by rw [ta,sa,mul_comm],by rw [tb,sb,mul_comm]⟩
  · rcases evenB with h | h
    · exact (primT ⟨ta ▸ even m n,h⟩).elim
    · exact (primS ⟨sa ▸ even r s,h⟩).elim

/-- Opposite square cells about a nonzero square midpoint are both positive:
a zero would make the other cell twice a square. -/
theorem square_grid_positive {e : ℕ} (he : 0 < e) {a b : ℤ}
    (sq : ∀ i j, IsSquare (grid ((e:ℤ)^2) a b i j)) :
    ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j) := by
  intro i j
  let G := grid ((e:ℤ)^2) a b
  have opp : G i j + G (Fin.rev i) (Fin.rev j) = 2*(e:ℤ)^2 := by
    fin_cases i <;> fin_cases j <;> norm_num [G,grid,Fin.rev] <;> ring
  obtain ⟨p,hp⟩ := (sq i j).exists_sq
  obtain ⟨q,hq⟩ := (sq (Fin.rev i) (Fin.rev j)).exists_sq
  change G i j = _ at hp
  change G _ _ = _ at hq
  have pn : p ≠ 0 := by
    rintro rfl
    rw [hp,hq] at opp
    norm_num at opp
    have qeq : (q:ℚ)^2 = 2*(e:ℚ)^2 := by exact_mod_cast opp
    apply (by decide +kernel : ¬ IsSquare (2:ℚ))
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨q/e,by rw [div_pow,qeq]; field_simp [show (e:ℚ) ≠ 0 by positivity]⟩
  change PositiveSquare (G i j)
  exact ⟨by rw [hp]; exact sq_pos_of_ne_zero pn,p.natAbs,by simpa using hp⟩

/-- Five explicit homogeneous forms in four integers must be squares. -/
theorem official_iff_euclidean :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (m n r s : ℤ),
        let A := (m^2-n^2)*(2*r*s)
        let B := (2*m*n)*(r^2-s^2)
        let M := (m^2+n^2)*(r^2+s^2)
        A≠0 ∧ B≠0 ∧ IsSquare M ∧ Pair M A ∧ Pair M B := by
  constructor
  · intro h
    obtain ⟨e,T,S,he,eq,ha,hb,_,ac,bd⟩ := official_iff_four_corner_tests.mp h
    obtain ⟨m,n,r,s,M,A,B⟩ := opposite_parameters T S ac bd
    have eprod : (e:ℤ)^2=(T.h:ℤ)*S.h := by exact_mod_cast eq
    have heq := eprod.trans M
    refine ⟨m,n,r,s,A ▸ ha,B ▸ hb,(isSquare_iff_exists_sq _).mpr ⟨e,heq.symm⟩,?_,?_⟩
    · rwa [←heq,←A]
    · rwa [←heq,←B]
  · rintro ⟨m,n,r,s,ha,hb,sm,ac,bd⟩
    let A := (m^2-n^2)*(2*r*s)
    let B := (2*m*n)*(r^2-s^2)
    let M := (m^2+n^2)*(r^2+s^2)
    change A ≠ 0 at ha
    change B ≠ 0 at hb
    change IsSquare M at sm
    change Pair M A at ac
    change Pair M B at bd
    obtain ⟨v,hv⟩ := sm.exists_sq
    have hp : 0 < M := by
      obtain ⟨p,ep⟩ := ac.1.exists_sq
      obtain ⟨q,eq⟩ := ac.2.exists_sq
      have pn := sq_nonneg p
      have qn := sq_nonneg q
      omega
    let e := v.natAbs
    have eq : M=(e:ℤ)^2 := by simpa [e] using hv
    have he : 0 < e := Nat.pos_of_ne_zero (fun hz => by simp [hz] at eq; omega)
    obtain ⟨x,y,z,w⟩ := four_edge_roots m n r s
    have edges (v l : ℤ) (q : v=l^2) : IsSquare v := (isSquare_iff_exists_sq _).mpr ⟨l,q⟩
    have xx := edges _ _ x
    have yy := edges _ _ y
    have zz := edges _ _ z
    have ww := edges _ _ w
    rcases ac with ⟨ca,cb⟩
    rcases bd with ⟨cc,cd⟩
    have sq : ∀ i j, IsSquare (grid M A B i j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [grid,M,A,B] at * <;> assumption
    rw [eq] at sq
    exact official_iff_nonzero_offsets.mpr ⟨e,A,B,he,ha,hb,square_grid_positive he sq⟩

#print axioms square_grid_positive
#print axioms opposite_parameters
#print axioms official_iff_euclidean
end MagicSquareEuclidean
