import MagicSquareResearch.SquarefreeDoublePairGeometry

/-! All six physical placements of the two weights 2. -/
namespace MagicSquareCenter.SquarefreeDoublePair

def coordinates (a b : ℚ) : Fin 4 → ℚ := ![a,b,a+b,a-b]

def CircleTest (r t : ℚ) : Prop := r≠0 ∧ t≠0 ∧ r^2+t^2=1

def MixedTest (a b : ℚ) : Prop :=
  ∃ P : PairData a (a+b) b (a-b),
    (P.s=2*P.r^2-1 ∧ IsSquare (4*P.r^4-12*P.r^3-15*P.r^2+12*P.r+12)) ∨
    (P.s= -(2*P.r^2-1) ∧ (1-8*P.r^2*(1+P.r))*a=4*P.r^2*(2*P.r+3)*b)

/-- The sharpened geometric conditions on the unordered positions of
the doubled coefficients. The four mixed placements use signed corner
coordinates to put the selected edge in the sum position. -/
def LayoutTest (a b : ℚ) (i j : Fin 4) : Prop :=
  match (min i.val j.val,max i.val j.val) with
  | (0,1) => ∃ r t : ℚ, CircleTest r t ∧ IsSquare (1-4*r^2*(1-r^2)^2)
  | (0,2) => MixedTest a b
  | (0,3) => MixedTest a (-b)
  | (1,2) => MixedTest b a
  | (1,3) => MixedTest b (-a)
  | (2,3) => ∃ r t : ℚ, CircleTest r t ∧ IsSquare (16*r^4-15*r^2+3)
  | _ => False

private def swapHigh {u v x y : ℚ} (P : PairData u v x y) : PairData v u x y :=
  ⟨P.r,P.t,P.s,P.rne,P.tne,P.circle,by linear_combination P.high,P.low,P.sign⟩

private def swapLow {u v x y : ℚ} (P : PairData u v x y) : PairData u v y x :=
  ⟨P.r,P.t,P.s,P.rne,P.tne,P.circle,P.high,by linear_combination P.low,P.sign⟩

private def negHighRight {u v x y : ℚ} (P : PairData u v x y) : PairData u (-v) x y :=
  ⟨-P.r,P.t,P.s,neg_ne_zero.mpr P.rne,P.tne,by simpa using P.circle,
    by linear_combination P.high,by simpa using P.low,by simpa using P.sign⟩

private def negLowLeft {u v x y : ℚ} (P : PairData u v x y) : PairData u v (-x) y :=
  ⟨P.r,P.t,-P.s,P.rne,P.tne,P.circle,P.high,by linear_combination P.low,by
    rcases P.sign with e|e
    · exact Or.inr (by rw [e])
    · exact Or.inl (by rw [e,neg_neg])⟩

private theorem toMixedTest {a b : ℚ} (an : a≠0) (bn : b≠0) (P : PairData a (a+b) b (a-b)) :
    MixedTest a b :=
  ⟨P,mixed_condition an bn P⟩

set_option maxHeartbeats 2000000 in
private theorem order_table : ∀ i j k l : Fin 4, i<j → k<l →
    i≠k → i≠l → j≠k → j≠l →
    (i=0 ∧ j=1 ∧ k=2 ∧ l=3) ∨ (i=0 ∧ j=2 ∧ k=1 ∧ l=3) ∨
    (i=0 ∧ j=3 ∧ k=1 ∧ l=2) ∨ (i=1 ∧ j=2 ∧ k=0 ∧ l=3) ∨
    (i=1 ∧ j=3 ∧ k=0 ∧ l=2) ∨ (i=2 ∧ j=3 ∧ k=0 ∧ l=1) := by
  intro i j k l ij kl ik il jk jl
  change i.val<j.val at ij
  change k.val<l.val at kl
  simp only [Fin.ext_iff] at *
  omega

private theorem sorted_test {a b : ℚ} (an : a≠0) (bn : b≠0) (cn : a+b≠0) (dn : a-b≠0)
    {i j k l : Fin 4} (ij : i<j) (kl : k<l)
    (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l)
    (P : PairData (coordinates a b i) (coordinates a b j) (coordinates a b k) (coordinates a b l)) :
    LayoutTest a b i j := by
  rcases order_table i j k l ij kl ik il jk jl with H|H|H|H|H|H
  · rcases H with ⟨rfl,rfl,rfl,rfl⟩
    change PairData a b (a+b) (a-b) at P
    exact ⟨P.r,P.t,⟨P.rne,P.tne,P.circle⟩,corners_square an bn P⟩
  · rcases H with ⟨rfl,rfl,rfl,rfl⟩
    change PairData a (a+b) b (a-b) at P
    exact toMixedTest an bn P
  · rcases H with ⟨rfl,rfl,rfl,rfl⟩
    change PairData a (a-b) b (a+b) at P
    apply toMixedTest an (neg_ne_zero.mpr bn)
    simpa [sub_eq_add_neg] using negLowLeft P
  · rcases H with ⟨rfl,rfl,rfl,rfl⟩
    change PairData b (a+b) a (a-b) at P
    apply toMixedTest bn an
    have H := swapLow (negLowLeft (swapLow P))
    simpa [add_comm a b,neg_sub] using H
  · rcases H with ⟨rfl,rfl,rfl,rfl⟩
    change PairData b (a-b) a (a+b) at P
    apply toMixedTest bn (neg_ne_zero.mpr an)
    have H := negLowLeft (negHighRight P)
    simpa [add_comm a b,neg_sub,sub_eq_add_neg] using H
  · rcases H with ⟨rfl,rfl,rfl,rfl⟩
    change PairData (a+b) (a-b) a b at P
    exact ⟨P.r,P.t,⟨P.rne,P.tne,P.circle⟩,edges_square cn dn P⟩

private theorem layout_comm (a b : ℚ) (i j : Fin 4) :
    LayoutTest a b i j ↔ LayoutTest a b j i := by
  simp only [LayoutTest,min_comm i.val j.val,max_comm i.val j.val]

/-- Every permutation of the columns satisfies the test for the actual
placement of its two doubled physical columns. -/
theorem layout_of_pairs {a b : ℚ} (nz : ∀ j, coordinates a b j≠0)
    (σ : Equiv.Perm (Fin 4))
    (P : PairData (coordinates a b (σ.symm 2)) (coordinates a b (σ.symm 3))
      (coordinates a b (σ.symm 0)) (coordinates a b (σ.symm 1))) :
    LayoutTest a b (σ.symm 2) (σ.symm 3) := by
  let i := σ.symm 2
  let j := σ.symm 3
  let k := σ.symm 0
  let l := σ.symm 1
  have K {u v : Fin 4} (h : u≠v) : σ.symm u≠σ.symm v := σ.symm.injective.ne h
  have an : a≠0 := nz 0
  have bn : b≠0 := nz 1
  have cn : a+b≠0 := nz 2
  have dn : a-b≠0 := nz 3
  rcases lt_or_gt_of_ne (show i≠j from K (by decide)) with ij|ij
  · rcases lt_or_gt_of_ne (show k≠l from K (by decide)) with kl|kl
    · exact sorted_test an bn cn dn ij kl (K (by decide)) (K (by decide)) (K (by decide)) (K (by decide)) P
    · exact sorted_test an bn cn dn ij kl (K (by decide)) (K (by decide)) (K (by decide)) (K (by decide)) (swapLow P)
  · apply (layout_comm a b i j).mpr
    rcases lt_or_gt_of_ne (show k≠l from K (by decide)) with kl|kl
    · exact sorted_test an bn cn dn ij kl (K (by decide)) (K (by decide)) (K (by decide)) (K (by decide)) (swapHigh P)
    · exact sorted_test an bn cn dn ij kl (K (by decide)) (K (by decide)) (K (by decide)) (K (by decide)) (swapLow (swapHigh P))

#print axioms layout_of_pairs
end MagicSquareCenter.SquarefreeDoublePair
