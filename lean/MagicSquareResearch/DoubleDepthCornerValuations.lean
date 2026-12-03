import MagicSquareResearch.ThreePrimeSharedCornerBalancedFinish
import MagicSquareResearch.ThreePrimeSharedEdgeBridge
import MagicSquareResearch.OffsetProductOverlapTripleLight

/-! Recover the exceptional depth-two indices directly from the four physical displacements. -/
namespace MagicSquareCenter.DoubleDepthCorners

open ThreePrimeResidual ThreePrimeResidual.Physical.Binary.ThreeBlock
open ThreePrimeResidual.DoubleInterior (depths)
open OffsetProductOverlap

/-- Each column records the smaller of the two allocated exponents at each
of the three Gaussian prime pairs. This also handles midpoint allocations. -/
theorem truncated_valuation {e : ℕ} {p k : Fin 3 → ℕ} (H : Powers e p k)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*k i) (rep : Represents a k I x y) (i : Fin 3) (j : Fin 4) :
    min (2*k i) ((directions x y j).natAbs.factorization (p i)) =
      2*min (I j i) (2*k i-I j i) := by
  let idx := fun (l : Fin 3) (t : Fin 4) => I t l
  have fit : |offset (PhaseRelations.columnWords a k idx j)| = |directions x y j| := by
    simpa only [PhaseRelations.columnWords,Fin.prod_univ_three,TwoPrimeCenter.block,fullWord,
      Physical.block,idx,mul_assoc] using rep j
  have odd (l) : p l%2=1 := by
    have := primitive_center_prime_mod_four (H.prime l) (H.dvd_center l) prim sq
    omega
  obtain ⟨L,R⟩ := PhaseRelations.word_multiplicities p k a H.prime odd H.different N idx
    (fun l t => bound t l) i j
  have nz := PhaseRelations.columnWords_ne_zero p k a H.prime N idx j
  obtain ⟨n,C,U⟩ := OffsetDenominator.offset_content (H.prime i) (odd i) (N i) nz
    (bound j i) L R fit
  have dn := Int.natAbs_ne_zero.mpr (direction_ne_zero distinct j)
  let m := 2*min (I j i) (2*k i-I j i)
  change (directions x y j).natAbs=(p i)^m*n at C
  have sub (ne : I j i ≠ k i) : ¬p i∣n := U ne
  have val := ((H.prime i).pow_dvd_iff_le_factorization dn).mp (show (p i)^m ∣ _ from ⟨n,C⟩)
  change min _ _=m
  by_cases mid : I j i=k i
  · have eq : m=2*k i := by dsimp [m]; rw [mid]; omega
    rw [eq] at val ⊢
    exact min_eq_left val
  · have n0 : n≠0 := by intro z; exact sub mid (z ▸ dvd_zero _)
    have v : (directions x y j).natAbs.factorization (p i)=m := by
      rw [C,Nat.factorization_mul (pow_ne_zero _ (H.prime i).ne_zero) n0,
        Finsupp.add_apply,Nat.factorization_pow_self (H.prime i),Nat.factorization_eq_zero_of_not_dvd (sub mid),add_zero]
    rw [v]
    apply min_eq_right
    dsimp [m]
    omega

theorem double_depth_powers {e p q r : ℕ} (root : e=p^2*q^2*r) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) : Powers e ![p,q,r] depths := by
  refine ⟨?_,?_,by decide,?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all
  · simpa [depths] using root

/-- A common exact valuation two is necessarily at an edge, at primes 1
modulo eight. If the simple prime divides no other displacement, one of
the two fourth-power residue and height comparisons holds as well. -/
theorem shared_offset {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j)) {e p q r : ℕ}
    (center : g 1 1=(e:ℤ)^2) (root : e=p^2*q^2*r) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) (j : Fin 4) :
    let a := g 0 0-g 1 1
    let b := g 0 2-g 1 1
    let d := directions a b
    (d j).natAbs.factorization p=2 → (d j).natAbs.factorization q=2 →
    2≤j.val ∧ p%8=1 ∧ q%8=1 ∧
      ((∀ t, t≠j → ¬(r:ℤ) ∣ d t) → SharedEdge.PrimeConditions p q) := by
  intro x y d vp vq
  have H := double_depth_powers root hp hq hr pq pr qr
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center
    (show e=p^2*q^2*r^1 by simpa using root) hp hq hr (by decide)
  have board : g=grid ((e:ℤ)^2) x y := ((lines_iff g s).mp lines).2.trans
    (congrArg (fun m => grid m x y) center)
  have prim' := board ▸ prim
  have sq' : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j) := by rw [←board]; exact sq
  obtain ⟨a,I,N,B,rep⟩ := physical_indices H prim' sq'
  have val := truncated_valuation H prim' (board ▸ distinct) sq' N B rep
  have sp := val 0 j
  have sqv := val 1 j
  change min 4 ((d j).natAbs.factorization p)=2*min (I j 0) (4-I j 0) at sp
  change min 4 ((d j).natAbs.factorization q)=2*min (I j 1) (4-I j 1) at sqv
  rw [vp] at sp
  rw [vq] at sqv
  have P : I j 0=1 ∨ I j 0=3 := by omega
  have Q : I j 1=1 ∨ I j 1=3 := by omega
  have edge : 2≤j.val := by
    by_contra! h
    exact SharedCornerBalanced.Finish.shared_corner_excluded lines distinct sq H center N B rep h P Q
  have mod8 (l : ℕ) (hl : l.Prime) (le : l∣e) (v : (d j).natAbs.factorization l=2) : l%8=1 := by
    have divides := Nat.dvd_of_factorization_pos (n:=(d j).natAbs) (p:=l) (by omega)
    have divZ : (l:ℤ)∣d j := Int.natCast_dvd.mpr divides
    apply primitive_center_edge_prime_mod_eight hl le prim' sq'
    have pos : j=2 ∨ j=3 := by omega
    rcases pos with rfl|rfl
    · exact Or.inl divZ
    · exact Or.inr divZ
  refine ⟨edge,mod8 p hp (H.dvd_center 0) vp,mod8 q hq (H.dvd_center 1) vq,?_⟩
  intro unit
  apply (SharedEdge.square_conditions lines distinct sq H center N B rep edge P Q ?_).2
  intro t ne
  have v := Nat.factorization_eq_zero_of_not_dvd (fun h => unit t ne (Int.natCast_dvd.mpr h))
  have vv := val 2 t
  change min 2 ((d t).natAbs.factorization r)=2*min (I t 2) (2-I t 2) at vv
  rw [v] at vv
  have b : I t 2≤2 := B t 2
  omega

#print axioms double_depth_powers
#print axioms truncated_valuation
#print axioms shared_offset
end MagicSquareCenter.DoubleDepthCorners
