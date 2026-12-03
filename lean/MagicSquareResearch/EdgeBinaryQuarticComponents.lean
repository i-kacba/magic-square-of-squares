import MagicSquareResearch.EdgeBinaryQuarticBlocks

/-! Local conjugate signs read from the actual Gaussian words. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual

def plusRoot (w : G) : ℤ := w.re+w.im
def minusRoot (w : G) : ℤ := w.re-w.im

theorem word_square_roots (w : G) :
    (plusRoot w)^2 = normZ w + offset w ∧
    (minusRoot w)^2 = normZ w - offset w := by
  simp only [plusRoot, minusRoot, normZ, offset, pow_two, Zsqrtd.im_mul]
  constructor <;> ring

private def imaginaryUnit : G := ⟨0,1⟩

private theorem residue_eval {p : ℕ} (E : G →+* ZMod p) (w : G) :
    E w = (w.re : ZMod p)+(w.im : ZMod p)*E imaginaryUnit := by
  have eq : w = (w.re : G)+(w.im : G)*imaginaryUnit := by
    ext <;> simp [imaginaryUnit]
  conv_lhs => rw [eq]
  rw [map_add, map_mul, map_intCast, map_intCast]

private theorem imaginary_square {p : ℕ} (E : G →+* ZMod p) :
    (E imaginaryUnit)^2 = -1 := by
  rw [← map_pow, show imaginaryUnit^2 = (-1:G) by
    ext <;> norm_num [pow_two, imaginaryUnit, Zsqrtd.re_mul, Zsqrtd.im_mul], map_neg, map_one]

private theorem root_ratio {p : ℕ} [Fact p.Prime] (E : G →+* ZMod p) (w : G)
    (two : (2 : ZMod p) ≠ 0) (hn : (normZ w : ZMod p) = 0)
    (x0 : (plusRoot w : ZMod p) ≠ 0) :
    let x : ZMod p := plusRoot w
    let y : ZMod p := minusRoot w
    let i := E imaginaryUnit
    (y = -i*x ↔ E w=0) ∧ (y = -i*x ∨ y=i*x) ∧ -i*x ≠ i*x := by
  intro x y i
  have ii : i^2 = -1 := imaginary_square E
  have iz : i ≠ 0 := by
    intro z
    have nd : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    exact nd (by simpa [z] using ii.symm)
  have no : -i*x ≠ i*x := by
    intro h
    exact mul_ne_zero (mul_ne_zero two iz) (show x ≠ 0 from x0)
      (by linear_combination -h)
  have zero : y+i*x=(1+i)*E w := by
    rw [residue_eval E]
    change ((w.re-w.im : ℤ) : ZMod p) + i*((w.re+w.im : ℤ) : ZMod p) =
      (1+i)*((w.re : ZMod p)+(w.im : ZMod p)*i)
    push_cast
    linear_combination -(w.im : ZMod p)*ii
  have unit : 1+i ≠ 0 := by
    intro h
    have j : i=(-1 : ZMod p) := by linear_combination h
    have h' : (1 : ZMod p) = -1 := by simpa [j] using ii
    exact two (by linear_combination h')
  have hsq : y^2 = -(x^2) := by
    change ((w.re-w.im : ℤ) : ZMod p)^2 = -(((w.re+w.im : ℤ) : ZMod p)^2)
    push_cast
    have hh : (w.re : ZMod p)^2 + (w.im : ZMod p)^2 = 0 := by
      simpa only [normZ, Int.cast_add, Int.cast_pow] using hn
    linear_combination 2*hh
  have signs : y = -i*x ∨ y = i*x := by
    have eq : (y+i*x)*(y-i*x) = 0 := by linear_combination hsq- x^2*ii
    rcases mul_eq_zero.mp eq with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨?_,signs,no⟩
  constructor
  · intro h
    have eq : (1+i)*E w=0 := by rw [←zero,h]; ring
    exact (mul_eq_zero.mp eq).resolve_left unit
  · intro h
    rw [h,mul_zero] at zero
    linear_combination zero

/-- Equality of the two unsigned corner products records opposite Gaussian
components. The comparison includes the signs of both roots of each word. -/
theorem corner_products_eq_iff_opposite {p : ℕ} [Fact p.Prime]
    (E : G →+* ZMod p) (a b : G) (two : (2 : ZMod p) ≠ 0)
    (an : (normZ a : ZMod p) = 0) (bn : (normZ b : ZMod p) = 0)
    (a0 : (plusRoot a : ZMod p) ≠ 0) (b0 : (plusRoot b : ZMod p) ≠ 0) :
    ((2*minusRoot a*minusRoot b : ℤ) : ZMod p) =
      ((2*plusRoot a*plusRoot b : ℤ) : ZMod p) ↔
      (E a = 0 ∧ E b ≠ 0) ∨ (E a ≠ 0 ∧ E b = 0) := by
  let i := E imaginaryUnit
  let x : ZMod p := plusRoot a
  let y : ZMod p := plusRoot b
  let u : ZMod p := minusRoot a
  let v : ZMod p := minusRoot b
  obtain ⟨ea, sa, na⟩ := root_ratio E a two an a0
  obtain ⟨eb, sb, nb⟩ := root_ratio E b two bn b0
  change (u = -i*x ↔ _) at ea
  change (v = -i*y ↔ _) at eb
  change u = -i*x ∨ u = i*x at sa
  change v = -i*y ∨ v = i*y at sb
  change -i*x ≠ i*x at na
  change -i*y ≠ i*y at nb
  have ii : i^2 = -1 := imaginary_square E
  have nz : 2*x*y ≠ -(2*x*y) := by
    intro h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two two) a0) b0
      (by change 2*2*x*y=0; linear_combination h)
  push_cast
  change 2*u*v = 2*x*y ↔ _
  have nzA (ha : u = i*x) : E a ≠ 0 := fun h => na ((ea.mpr h).symm.trans ha)
  have nzB (hb : v = i*y) : E b ≠ 0 := fun h => nb ((eb.mpr h).symm.trans hb)
  rcases sa with ha | ha <;> rcases sb with hb | hb
  · have eq : 2*u*v = -(2*x*y) := by rw [ha,hb]; linear_combination 2*x*y*ii
    rw [eq]
    simp [ea.mp ha, eb.mp hb, Ne.symm nz]
  · have eq : 2*u*v = 2*x*y := by rw [ha,hb]; linear_combination -2*x*y*ii
    rw [eq]
    simp [ea.mp ha, nzB hb]
  · have eq : 2*u*v = 2*x*y := by rw [ha,hb]; linear_combination -2*x*y*ii
    rw [eq]
    simp [nzA ha, eb.mp hb]
  · have eq : 2*u*v = -(2*x*y) := by rw [ha,hb]; linear_combination 2*x*y*ii
    rw [eq]
    simp [nzA ha, nzB hb, Ne.symm nz]

private theorem eval_norm {p : ℕ} (E : G →+* ZMod p) (w : G) :
    E w * E (star w) = (normZ w : ZMod p) := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, ← normZ_eq, map_intCast]

/-- At a selected split prime the zero component of each original word
recovers its endpoint. The factorization retains the original units. -/
theorem component_zero_iff_nonzero_index {e : ℕ} (i : e.primeFactors)
    (π : e.primeFactors → G) (norm : ∀ l, normZ (π l) = (l : ℕ))
    (idx : e.primeFactors → Fin 4 → ℕ) (j : Fin 4) {u w : G} (unit : u.norm.natAbs = 1)
    (factored : w = u*∏ l : e.primeFactors, TwoPrimeCenter.block (π l) (e.factorization l) (idx l j))
    [Fact (Nat.Prime (i : ℕ))] (E : G →+* ZMod (i : ℕ))
    (kill : E (π i) = 0) (survive : E (star (π i)) ≠ 0) :
    E w = 0 ↔ idx i j ≠ 0 := by
  classical
  have hp : (i : ℕ).Prime := (Nat.mem_primeFactors.mp i.property).1
  have u0 : E u ≠ 0 := by
    have I : normZ u = 1 := by rw [normZ_eq, ← GaussianInt.abs_natCast_norm, unit]; rfl
    have eq := eval_norm E u
    rw [I, Int.cast_one] at eq
    exact fun z => (one_ne_zero : (1 : ZMod (i : ℕ)) ≠ 0) (by simpa [z] using eq.symm)
  have other (l : e.primeFactors) (ne : l ≠ i) : E (π l) ≠ 0 ∧ E (star (π l)) ≠ 0 := by
    have hq := (Nat.mem_primeFactors.mp l.property).1
    have notdvd : ¬ (i : ℕ) ∣ (l : ℕ) :=
      fun pd => ne (Subtype.val_injective ((Nat.prime_dvd_prime_iff_eq hp hq).mp pd).symm)
    have V : (((l : ℕ) : ZMod (i : ℕ))) ≠ 0 := fun z =>
      notdvd ((ZMod.natCast_eq_zero_iff (l : ℕ) (i : ℕ)).mp z)
    have eq := eval_norm E (π l)
    rw [norm l, Int.cast_natCast] at eq
    exact ⟨fun z => V (by simpa [z] using eq.symm), fun z => V (by simpa [z] using eq.symm)⟩
  rw [factored, map_mul, map_prod, mul_eq_zero, or_iff_right u0]
  simp only [TwoPrimeCenter.block, map_mul, map_pow]
  constructor
  · intro z iz
    apply (Finset.prod_ne_zero_iff.mpr (fun l _ => ?_)) z
    by_cases same : l = i
    · subst l
      rw [iz, pow_zero, one_mul]
      exact pow_ne_zero _ survive
    · exact mul_ne_zero (pow_ne_zero _ (other l same).1) (pow_ne_zero _ (other l same).2)
  · intro ne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [kill, zero_pow ne]

/-- A residue map detecting the zero component of the chosen split generator. -/
theorem exists_split_eval {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1)
    {π : G} (norm : normZ π = (p : ℤ)) :
    ∃ E : G →+* ZMod p, E π = 0 ∧ E (star π) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C⟩ := ThreePrimeResidual.component hp odd norm
  let red : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _
  let E := red.comp C.f
  have pow : (E π)^2 = 0 := by
    change (red (C.f π))^2 = 0
    rw [← map_pow, C.kill, map_zero]
  exact ⟨E, (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp pow, (C.other.map red).ne_zero⟩

#print axioms exists_split_eval
#print axioms word_square_roots
#print axioms corner_products_eq_iff_opposite
#print axioms component_zero_iff_nonzero_index

end MagicSquareCenter.EdgeBinaryQuartic
