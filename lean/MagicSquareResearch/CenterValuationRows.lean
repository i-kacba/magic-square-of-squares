import MagicSquareResearch.CenterGaussianWords
import MagicSquareResearch.SupportTorusRankTwoRows

/-! Normalized exponent rows of the four physical opposite pairs. -/
namespace MagicSquareCenter.GaussianWords
open ThreePrimeResidual MagicSquares.Witness MagicSquareSupportTorus

def weight (k t : ℕ) : ℚ := ((t:ℚ)-k)/k

private theorem abs_weight {k t : ℕ} (K : 0<k) (T : t≤2*k) : |weight k t|≤1 := by
  have pos : (0:ℚ)<k := by exact_mod_cast K
  have le : (t:ℚ)≤2*(k:ℚ) := by exact_mod_cast T
  have nonneg : (0:ℚ)≤t := by positivity
  rw [weight,abs_le]
  exact ⟨(le_div_iff₀ pos).mpr (by linarith),(div_le_iff₀ pos).mpr (by linarith)⟩

private theorem endpoint_weight {k t : ℕ} (K : 0<k) (T : TwoPrimeCenter.Regular k t) :
    |weight k t|=1 := by
  have nz : (k:ℚ)≠0 := by exact_mod_cast K.ne'
  rcases T with rfl|rfl <;> simp [weight,nz] <;> field_simp <;> ring_nf

theorem row_extremal {e : ℕ} {a b : ℤ} (he : 0<e) (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))| = |directions a b j|)
    (i : e.primeFactors) : ExtremalRow (fun j => weight (e.factorization i) (idx i j)) := by
  classical
  obtain ⟨hp,dvd,_⟩ := Nat.mem_primeFactors.mp i.property
  have K := hp.factorization_pos_of_dvd he.ne' dvd
  refine ⟨fun j => abs_weight K (bound i j),?_⟩
  let reg (j : Fin 4) := TwoPrimeCenter.Regular (e.factorization i) (idx i j)
  have div (j : Fin 4) (h : ¬reg j) : ((i:ℕ):ℤ) ∣ directions a b j := by
    have D := TwoPrimeCenter.block_exception (norm i) (bound i j) h
    have P := D.trans (Finset.dvd_prod_of_mem
      (fun l : e.primeFactors => TwoPrimeCenter.block (π l) (e.factorization l) (idx l j)) (Finset.mem_univ i))
    have O := (dvd_pow_self ((i:ℕ):ℤ) (by decide : 2≠0)).trans (FullPrime.rational_square_divides_offset P)
    rcases abs_eq_abs.mp (fit j) with E|E <;> rw [E] at O
    · exact O
    · exact dvd_neg.mp O
  by_cases all : ∀ j, reg j
  · exact ⟨0,fun j _ => endpoint_weight K (all j)⟩
  push Not at all
  obtain ⟨j,J⟩ := all
  refine ⟨j,fun l ne => endpoint_weight K (by
    by_contra neg
    have mod4 := primitive_center_prime_mod_four hp dvd prim sq
    exact no_two_directions hp (by omega) ne (primitive_center_prime_not_dvd_both_offsets prim hp dvd)
      ⟨div l neg,div j J⟩)⟩

private theorem block_star {z : G} {k t u : ℕ} (B : u≤2*k) (eq : t=2*k-u) :
    TwoPrimeCenter.block z k t=star (TwoPrimeCenter.block z k u) := by
  simp only [TwoPrimeCenter.block,eq,show 2*k-(2*k-u)=u by omega,star_mul,star_pow,star_star]

/-- Equality of every exponent column up to a common sign repeats an offset magnitude. -/
theorem columns_separated {ι : Type*} [Fintype ι] (π : ι → G) (k : ι → ℕ)
    (K : ∀ i, 0<k i) (idx : ι → Fin 4 → ℕ) (bound : ∀ i j, idx i j≤2*k i)
    {m a b : ℤ} (distinct : (grid m a b).Injective2)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (k i) (idx i j))|=|directions a b j|)
    {j l : Fin 4} (ne : j≠l) :
    ¬ ((∀ i, weight (k i) (idx i j)=weight (k i) (idx i l)) ∨
       (∀ i, weight (k i) (idx i j)= -weight (k i) (idx i l))) := by
  classical
  let w (j : Fin 4) := ∏ i, TwoPrimeCenter.block (π i) (k i) (idx i j)
  have F : Physical.Fits w a b := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have inj := (MagicNumbers.magnitudes_of_fits distinct F).2
  have nz (i) : (k i:ℚ) ≠ 0 := by exact_mod_cast (K i).ne'
  rintro (same|opp)
  · have eq (i) : idx i j=idx i l := by
      have E := same i
      unfold weight at E
      field_simp [nz] at E
      exact_mod_cast (show (idx i j:ℚ)=(idx i l:ℚ) by linarith)
    exact ne (inj (by dsimp only [w]; simp only [eq]))
  · have star_eq : w j=star (w l) := by
      dsimp only [w]
      rw [star_prod]
      apply Finset.prod_congr rfl
      intro i _
      apply block_star (bound i l)
      have E := opp i
      unfold weight at E
      field_simp [nz] at E
      have S : idx i j+idx i l=2*k i := by
        exact_mod_cast (show (idx i j:ℚ)+idx i l=2*(k i:ℚ) by linarith)
      omega
    exact ne (inj (by simp [star_eq,offset,←star_pow,Zsqrtd.im_star]))

#print axioms row_extremal
#print axioms columns_separated
end MagicSquareCenter.GaussianWords
