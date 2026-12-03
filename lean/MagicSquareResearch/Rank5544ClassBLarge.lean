import MagicSquareResearch.Rank5544ClassBSmall

/-! The two primes dividing the content of the first B conic. -/
namespace MagicSquareRank5544.ClassB
open MagicSquareCorner5544

private def reduced : Fin 3 → ℤ := ![-12554646797,9997,-1]

private theorem unit_data {p : ℕ} (mem : p=61 ∨ p=73) :
    (2:ZMod p)≠0 ∧ (∀ j, (reduced j:ZMod p)≠0) ∧ ((85:ℤ):ZMod p)≠0 := by
  rcases mem with rfl|rfl <;> decide +kernel

/-- Divide the first conic by its content 4453 = 61 * 73. Both points remain
primitive on the resulting unit conic. -/
theorem first_factor (mul : HilbertMulLeft) {p : ℕ} (mem : p=61 ∨ p=73)
    {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations classB (t^2) z)
    (tn : t≠0) (cp : IsCoprime (z 0) t) :
    hilbertFormula p (tangent true t z 0) (classA 0) = hilbertFormula p 4453 85 := by
  have hp : p.Prime := by rcases mem with rfl|rfl <;> decide
  let _ : Fact p.Prime := ⟨hp⟩
  let u := points true 0
  let v := projection t z 0
  have content : ∀ j, coeff true 0 j=4453*reduced j := by decide +kernel
  have q (w : Fin 3 → ℤ) : quad (coeff true 0) w=4453*quad reduced w := by
    simp only [quad,content]
    ring
  have eq : tangent true t z 0=4453*polar reduced u v := by
    change polar (coeff true 0) u v=_
    simp only [polar,content]
    ring
  have nz := tangent_nonzero (r:=true) tn h 0
  rw [eq] at nz ⊢
  have nn := (mul_ne_zero_iff.mp nz).2
  have pu : quad reduced u=0 := by decide +kernel
  have pv := project_conic (r:=true) h 0
  change quad (coeff true 0) v=0 at pv
  rw [q] at pv
  have hv := (mul_eq_zero.mp pv).resolve_left (by decide)
  have he := conic_even (p:=p) (unit_data mem).1
    (c:=reduced) (unit_data mem).2.1
    pu hv (show PrimitiveAt p u from ⟨0,by rcases mem with rfl|rfl <;> decide +kernel⟩)
    (project_primitive (r:=true) hp h cp (by rcases mem with rfl|rfl <;> decide +kernel) 0) nn
  change hilbertFormula p (4453*polar reduced u v) 85=_
  rw [mul hp (by decide) nn (by decide),hilbert_even_unit
    (by rcases mem with rfl|rfl <;> decide : p≠2) he
    (unit_data mem).2.2,mul_one]

/-- The arithmetic evaluator depends only on the three scalar summands of the polar. -/
private theorem eval_congr {p : ℕ} {k : ℤ} {c u : Fin 3 → ℤ} {x y : Fin 3 → ZMod (placeMod p)}
    (eq : ∀ j, (c j:ZMod (placeMod p))*u j*x j=(c j:ZMod (placeMod p))*u j*y j) :
    localEval p k c u x=localEval p k c u y := by
  have pol : polarAt c u x=polarAt c u y := by simp only [polarAt,eq]
  have ref (j : Fin 3) : reflectedAt c u x j=reflectedAt c u y j := by
    simp only [reflectedAt,pol]
    have e := congrArg (fun n : ZMod (placeMod p) => 2*n) (eq j)
    linear_combination -e
  have ch : chosen p c u x=chosen p c u y := by
    simp only [chosen,ref]
  simp only [localEval,pol,ch,ref]

private theorem omit_coordinates {p : ℕ} (mem : p=61 ∨ p=73)
    {i : Fin 3} (hi : i=1 ∨ i=2) (t u v w : ZMod (placeMod p)) :
    evalAt p i t u v w=evalAt p i t u 0 0 := by
  have k : ((classB 2:ℤ):ZMod (placeMod p))=0 ∧
      ((-classB 1:ℤ):ZMod (placeMod p))=0 := by rcases mem with rfl|rfl <;> decide +kernel
  rcases hi with rfl|rfl
  · apply eval_congr
    intro j
    fin_cases j
    · rfl
    · change (↑(classB 2):ZMod (placeMod p))*_*w=↑(classB 2)*_*0
      rw [k.1]; simp
    · rfl
  · apply eval_congr
    intro j
    fin_cases j
    · rfl
    · rfl
    · change (↑(-classB 1):ZMod (placeMod p))*_*v=↑(-classB 1)*_*0
      rw [k.2]; simp

def largeSign (p : ℕ) : ℤ := if p=61 then -1 else 1

abbrev LargeTestOver (p n : ℕ) (ev : Fin 3 → ZMod n → ZMod n → ZMod n → ZMod n → ℤ) := ∀ t u : ZMod n, (t≠0 ∨ u≠0) →
  9997*u^2=2175183219209*t^2 →
  hilbertFormula p 4453 85 * ev 1 t u 0 0 * ev 2 t u 0 0=largeSign p

abbrev LargeTest (p : ℕ) := LargeTestOver p (placeMod p) (evalAt p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem large_tests : LargeTest 61 ∧ LargeTest 73 := by
  exact ⟨(by decide +kernel : LargeTestOver 61 61 (evalAt 61)),
    (by decide +kernel : LargeTestOver 73 73 (evalAt 73))⟩

theorem large_places (mul : HilbertMulLeft) (signs : HilbertSigns) {p : ℕ}
    (mem : p=61 ∨ p=73) {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations classB (t^2) z) (tn : t≠0) (cp : IsCoprime (z 0) t) :
    localProduct true p t z=largeSign p := by
  have hp : p.Prime := by rcases mem with rfl|rfl <;> decide
  have hm : placeMod p=p := by rcases mem with rfl|rfl <;> rfl
  have test : LargeTest p := by
    rcases mem with rfl|rfl
    · exact large_tests.1
    · exact large_tests.2
  have kz : (44516641:ZMod (placeMod p))=0 := by rcases mem with rfl|rfl <;> decide
  have eq := test t (z 0) (by rw [hm]; exact primitive_pair hp cp)
    (by simpa [kz] using congrArg (fun n : ℤ => (n:ZMod (placeMod p))) (eq_one h))
  rw [← omit_coordinates mem (Or.inl rfl) _ _ (z 1) (z 2),
    ← omit_coordinates mem (Or.inr rfl) _ _ (z 1) (z 2)] at eq
  have sn : largeSign p≠0 := by unfold largeSign; split <;> decide
  have nn := mul_ne_zero_iff.mp (eq ▸ sn : hilbertFormula p 4453 85 *
    evalAt p 1 t (z 0) (z 1) (z 2) * evalAt p 2 t (z 0) (z 1) (z 2)≠0)
  change (∏ i : Fin 3, hilbertFormula p (tangent true t z i) (classA i)) = _
  rw [Fin.prod_univ_three,first_factor mul mem h tn cp,
    evalAt_sound mul signs hp h tn 1 (mul_ne_zero_iff.mp nn.1).2,
    evalAt_sound mul signs hp h tn 2 nn.2,eq]

#print axioms first_factor
#print axioms large_places
end MagicSquareRank5544.ClassB
