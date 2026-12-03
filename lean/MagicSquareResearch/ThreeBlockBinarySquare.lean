import MagicSquareResearch.ThreeBlockBinaryOrbit
import MagicSquareResearch.ThreeBlockBinaryWords
import MagicSquareResearch.ThreePrimeBinaryCornerSquare
import MagicSquareResearch.ThreePrimeBinaryCornerMixed
import MagicSquareResearch.ThreePrimeBinaryLast

/-! No primitive nine-square magic square has squarefree three-prime center root. -/
namespace ThreePrimeResidual.Physical.Binary.ThreeBlock
open MagicSquareCenter

/-- All 28 named classes are excluded on the same board. In class 17 the
third row after switching carries its original prime-power norm. -/
theorem binary_excluded {e p k} (H : Powers e p k) {A : Fin 3 → G} (B : Blocks A)
    (N : ∀ i, normZ (A i) = (p i : ℤ) ^ k i) {M : Matrix3} {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) (S : Aligned A M x y) : False := by
  obtain ⟨n,h,_,fit⟩ := named_fit S (physical_orbit H B N prim distinct sq S)
  have blocks := reordered_blocks B h
  have mem := class_in_four blocks distinct fit
  simp only [remaining,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact two_full_corner_excluded blocks distinct fit
  · exact corner_mixed_excluded blocks distinct fit
  · exact two_full_edge_excluded blocks distinct fit
  · let i := inverseRow ⟨h.val/4,by omega⟩ 2
    exact Last.excluded blocks (H.prime i) ((side_norm ..).trans (N i)) distinct fit

/-- For every simultaneous Gaussian representation of a primitive board with
three prime-power blocks, some local index is neither an endpoint nor the midpoint. -/
theorem not_local_binary {e p k} (H : Powers e p k) {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) {a : Fin 3 → G} {I : Indices}
    (N : ∀ i, normZ (a i) = p i) (rep : Represents a k I x y) : ¬LocalBinary k I := by
  intro bin
  obtain ⟨M,S⟩ := compress H.positive bin rep
  exact binary_excluded H (powered_blocks H prim sq N) (fun i => by rw [normZ_pow,N]) prim distinct sq S

/-- A primitive grid with three prime-power blocks would have an actual
opposite pair with a strictly interior, unbalanced index. -/
theorem physical_intermediate {e p k} (H : Powers e p k) {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) :
    ∃ (a : Fin 3 → G) (I : Indices), (∀ i, normZ (a i) = p i) ∧ (∀ j i, I j i ≤ 2*k i) ∧
      Represents a k I x y ∧ ∃ j i, 0 < I j i ∧ I j i < 2*k i ∧ I j i ≠ k i := by
  obtain ⟨a,I,N,bound,rep⟩ := physical_indices H prim sq
  refine ⟨a,I,N,bound,rep,?_⟩
  have bad := not_local_binary H prim distinct sq N rep
  unfold LocalBinary at bad
  push Not at bad
  obtain ⟨j,i,lo,mid,hi⟩ := bad
  have le := bound j i
  exact ⟨j,i,by omega,by omega,mid⟩

/-- The center root e is the product of three distinct primes, each once. -/
theorem squarefree_grid_excluded {e p q r : ℕ} (he : e=p*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) : False := by
  have H : Powers e ![p,q,r] (fun _ => 1) := by
    refine ⟨?_,?_,fun _ => Nat.zero_lt_one,?_⟩
    · intro i
      fin_cases i <;> assumption
    · intro i j eq
      fin_cases i <;> fin_cases j <;> simp_all
    · simpa using he
  obtain ⟨_,I,_,_,_,j,i,lo,hi,mid⟩ := physical_intermediate H prim distinct sq
  change I j i < 2 at hi
  change I j i ≠ 1 at mid
  omega

/-- Statement on the original integer array with all eight magic lines. -/
theorem squarefree_square_excluded {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) : False := by
  have board := ((lines_iff g s).mp lines).2
  rw [center] at board
  exact squarefree_grid_excluded he hp hq hr pq pr qr (board ▸ prim) (board ▸ distinct) (board ▸ sq)

#print axioms binary_excluded
#print axioms not_local_binary
#print axioms physical_intermediate
#print axioms squarefree_grid_excluded
#print axioms squarefree_square_excluded
end ThreePrimeResidual.Physical.Binary.ThreeBlock

namespace MagicSquares

/-- The natural-array formulation of the MagicSquares problem, restricted to
primitive squares with center entry (p*q*r)^2 for distinct primes. -/
theorem no_primitive_center_root_pqr {m : Fin 3 → Fin 3 → ℕ} {t e p q r : ℕ}
    (inj : m.Injective2) (sq : ∀ i j, 0 < m i j ∧ IsSquare (m i j))
    (rows : ∀ i, ∑ j, m i j=t) (cols : ∀ j, ∑ i, m i j=t)
    (diag : m 0 0+m 1 1+m 2 2=t) (anti : m 0 2+m 1 1+m 2 0=t)
    (prim : ∀ l : ℕ, l.Prime → ¬∀ i j, l ∣ m i j)
    (center : m 1 1=e^2) (he : e=p*q*r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) : False := by
  let g (i j : Fin 3) : ℤ := m i j
  have lines : MagicSquareCenter.Lines g (t:ℤ) := by
    refine ⟨fun i => ?_,fun j => ?_,?_,?_⟩
    · dsimp [g]; exact_mod_cast rows i
    · dsimp [g]; exact_mod_cast cols j
    · dsimp [g]; exact_mod_cast diag
    · dsimp [g]; exact_mod_cast anti
  apply ThreePrimeResidual.Physical.Binary.ThreeBlock.squarefree_square_excluded (g:=g) lines
    (e:=e) (p:=p) (q:=q) (r:=r) _ _ _ _ he hp hq hr pq pr qr
  · exact fun l prime all => prim l prime (fun i j => Int.natCast_dvd_natCast.mp (all i j))
  · intro i k j l eq
    exact inj (Int.natCast_inj.mp eq)
  · intro i j
    obtain ⟨pos,n,eq⟩ := sq i j
    exact ⟨by dsimp [g]; exact_mod_cast pos,n,by dsimp [g]; rw [eq]; push_cast; ring⟩
  · dsimp [g]; exact_mod_cast center

#print axioms no_primitive_center_root_pqr
end MagicSquares
