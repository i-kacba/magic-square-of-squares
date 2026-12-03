import MagicSquareResearch.ThreePrimeResidual

namespace ThreePrimeResidual

/-- Schwarz's weight convention for one Gaussian prime with block exponent k. -/
def factor (z : G) (k j : ℤ) := z^(k+j).toNat * (star z)^(k-j).toNat

/-- Rows p,q,r, columns corner,corner,edge,edge. -/
def weights (t : Bool) : Fin 3 → Fin 4 → ℤ :=
  ![![-2,-2,-1,-2], ![0,-1,if t then 1 else -1,1], ![-1,1,0,1]]

def column (t : Bool) (a b c : G) (j : Fin 4) :=
  factor a 2 (weights t 0 j) * factor b 1 (weights t 1 j) * factor c 1 (weights t 2 j)

private theorem columns_eq (t : Bool) (a b c : G) :
    column t a b c = ![c0 a b c,c1 a b c,e2 t a b c,e3 a b c] := by
  funext j
  fin_cases j <;> cases t
  · change (a^0 * (star a)^4) * (b^1 * (star b)^1) * (c^0 * (star c)^2) = c0 a b c
    simp [c0]
  · change (a^0 * (star a)^4) * (b^1 * (star b)^1) * (c^0 * (star c)^2) = c0 a b c
    simp [c0]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^2 * (star c)^0) = c1 a b c
    simp [c1]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^2 * (star c)^0) = c1 a b c
    simp [c1]
  · change (a^1 * (star a)^3) * (b^0 * (star b)^2) * (c^1 * (star c)^1) = e2 false a b c
    simp [e2]
  · change (a^1 * (star a)^3) * (b^2 * (star b)^0) * (c^1 * (star c)^1) = e2 true a b c
    simp [e2]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^2 * (star c)^0) = e3 a b c
    simp [e3]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^2 * (star c)^0) = e3 a b c
    simp [e3]

private theorem abs_layout {a b c d : ℤ}
    (h : (|c|=|a|+|b| ∧ |d|=|(|a| - |b|)|) ∨ (|d|=|a|+|b| ∧ |c|=|(|a| - |b|)|)) :
    Layout a b c d := by
  have pm (x : ℤ) : PM |x| x := by
    rcases le_or_gt 0 x with hx|hx
    · exact Or.inl (abs_of_nonneg hx)
    · exact Or.inr (abs_of_neg hx)
  have lift {x y : ℤ} (h : |x|=|y|) : PM x y := abs_eq_abs.mp h
  have sum : |(|a|+|b|)|=|a|+|b| := abs_of_nonneg (by positivity)
  rcases h with ⟨hc,hd⟩|⟨hd,hc⟩
  · exact ⟨|a|,|b|,pm a,pm b,lift (hc.trans sum.symm),lift hd⟩
  · refine ⟨|a|,-|b|,pm a,?_,?_,?_⟩
    · exact pm_neg (by simpa only [neg_neg] using pm b)
    · apply lift
      simpa only [sub_eq_add_neg] using hc
    · apply lift
      simpa only [sub_neg_eq_add,sum] using hd

/-- The two unordered absolute-edge equations have no solution for either
of the explicit weighted matrices, uniformly in the three primes. -/
theorem excluded_weighted_classes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (p4 : p%4=1) (q4 : q%4=1) (rOdd : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) :
    let d := fun j => |offset (column t a b c j)|
    ¬ ((d 2=d 0+d 1 ∧ d 3=|d 0-d 1|) ∨ (d 3=d 0+d 1 ∧ d 2=|d 0-d 1|)) := by
  dsimp only
  rw [columns_eq]
  intro h
  exact exclude_ece hp hq hr pq pr qr p4 q4 rOdd na nb nc t (abs_layout h)

#check excluded_weighted_classes
#print axioms excluded_weighted_classes
end ThreePrimeResidual
