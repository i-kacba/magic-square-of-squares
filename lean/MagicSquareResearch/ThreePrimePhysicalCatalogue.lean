import MagicSquareResearch.ThreePrimePhysicalTriples

/-! Completeness of the intermediate physical signatures before switches. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter

/-- All indices over the squared prime are either balanced (exponent 2)
or extreme (oriented exponent 0). Both lower rows already have this form. -/
def BalancedExtreme (M : Rows) := ∀ j, M.P j ≠ 1

/-- The outstanding binary case, stated on one physical grid. Excluding
it uses the repaired Schwarz argument with no ordering of the full rows. -/
def BalancedExtremeRealization (p q r : ℕ) (x y : ℤ) := ∃ (a b c : G) (M : Rows),
  normZ a=p ∧ normZ b=q ∧ normZ c=r ∧ Matches M a b c x y ∧ BalancedExtreme M

/-- The three row certificates and the exact physical orbit of an
intermediate configuration, with the original corner/edge ordering. -/
structure Intermediate (p q r : ℕ) (x y : ℤ) where
  a : G
  b : G
  c : G
  M : Rows
  m : Fin 4
  ha : normZ a=p
  hb : normZ b=q
  hc : normZ c=r
  aligned : Matches M a b c x y
  firstRow : ∀ j, M.P j = if j=m then 1 else 0
  raw : Audit.RawAdmissible m (code M.Q) (code M.R)
  listed : Audit.rawKey m (code M.Q) (code M.R) ∈ Audit.codes

/-- Every primitive full p²qr square gives either an actual balanced/extreme
realization or an admissible intermediate signature in the 134-class census. -/
theorem grid_alternative {p q r e : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) :
    BalancedExtremeRealization p q r x y ∨ Nonempty (Intermediate p q r x y) := by
  obtain ⟨a,b,c,M,ha,hb,hc,hm,inj⟩ := grid_words he hp hq hr pq pr qr prim distinct sq
  by_cases binary : BalancedExtreme M
  · exact Or.inl ⟨a,b,c,M,ha,hb,hc,hm,binary⟩
  have em : ∃ m, M.P m=1 := by simpa [BalancedExtreme] using binary
  obtain ⟨m,mark⟩ := em
  obtain ⟨P,Q,R⟩ := physical_row_shapes he hp hq hr prim sq ha hb hc hm
  have other {j} (h : j≠m) : M.P j=0 := by
    by_contra n
    exact h (P j m n (show M.P m≠0 by rw [mark]; decide))
  have row (j) : M.P j = if j=m then 1 else 0 := by
    by_cases h : j=m <;> simp [h,mark,other]
  have active (j) : (M.P j).val ≤ 1 := by rw [row]; split <;> decide
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have odd {s : ℕ} (hs : s.Prime) (se : s∣e) : s%2=1 := by
    have := primitive_center_prime_mod_four hs se prim sq
    omega
  have raw : Audit.RawAdmissible m (code M.Q) (code M.R) := by
    refine ⟨row_shape Q,row_shape R,?_,fun o => physical_frustration hp hq hr pq pr qr
      (odd hp pe) (odd hq qe) (odd hr re) ha hb hc hm inj o (fun i => active _)⟩
    intro i j ij im jm
    rw [code_digit,code_digit,code_digit,code_digit]
    by_contra! h
    exact ij (projectively_separated hm inj ((other im).trans (other jm).symm)
      (Fin.ext h.1) (Fin.ext h.2))
  exact Or.inr ⟨⟨a,b,c,M,m,ha,hb,hc,hm,row,raw,Audit.raw_mem raw⟩⟩

theorem grid_catalogue_of_no_balanced_extreme {p q r e : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    (no_balanced_extreme : ¬ BalancedExtremeRealization p q r x y) :
    Nonempty (Intermediate p q r x y) :=
  (grid_alternative he hp hq hr pq pr qr prim distinct sq).resolve_left no_balanced_extreme

#print axioms grid_alternative
#print axioms grid_catalogue_of_no_balanced_extreme

end ThreePrimeResidual.Physical
