import MagicSquareResearch.GlobalQuartetValuations
import MagicSquareResearch.TwoPrimeCenterEncoding
import MagicSquareResearch.ThreePrimeBinaryComparison
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Exact Gaussian multiplicities for all column allocations. -/
namespace MagicSquareCenter.PhaseRelations

open ThreePrimeResidual ThreePrimeResidual.Physical FullPrime

abbrev columnWords {ι : Type*} [Fintype ι] (π : ι → G) (k : ι → ℕ)
    (idx : ι → Fin 4 → ℕ) (j : Fin 4) :=
  ∏ i, TwoPrimeCenter.block (π i) (k i) (idx i j)

theorem gaussian_prime_of_norm {p : ℕ} (hp : p.Prime) {z : G} (N : normZ z=p) :
    Prime z := by
  have E : z.norm.natAbs=p := by rw [←normZ_eq,N,Int.natAbs_natCast]
  apply Irreducible.prime
  refine ⟨fun unit => hp.ne_one (E.symm.trans (Zsqrtd.norm_eq_one_iff.mpr unit)),?_⟩
  intro u v eq
  have P : u.norm.natAbs*v.norm.natAbs=p := by
    simpa only [Zsqrtd.norm_mul,Int.natAbs_mul] using
      (congrArg (fun w : G => w.norm.natAbs) eq).symm.trans E
  rcases (Nat.dvd_prime hp).mp (show u.norm.natAbs∣p from ⟨_,P.symm⟩) with one|eq'
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp one)
  · rw [eq'] at P
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp
      (Nat.eq_of_mul_eq_mul_left hp.pos (P.trans (mul_one p).symm)))

theorem multiplicity_product {ι : Type*} {g : G} (prime : Prime g)
    (s : Finset ι) (w : ι → G) (nz : ∀ i, w i≠0) :
    multiplicity g (∏ i ∈ s, w i)=∑ i ∈ s, multiplicity g (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiplicity_eq_zero.mpr (mt isUnit_iff_dvd_one.mpr prime.not_isUnit)]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      multiplicity_mul prime (FiniteMultiplicity.of_prime_left prime
        (mul_ne_zero (nz i) (Finset.prod_ne_zero_iff.mpr (fun j _ => nz j)))),ih]

private theorem pure_multiplicity {a b : G} (P : Prime a) (no : ¬a∣b) (bn : b≠0) (m n : ℕ) :
    multiplicity a (a^m*b^n)=m := by
  rw [multiplicity_mul P (FiniteMultiplicity.of_prime_left P
    (mul_ne_zero (pow_ne_zero _ P.ne_zero) (pow_ne_zero _ bn))),
    multiplicity_pow_self_of_prime P,
    (FiniteMultiplicity.of_prime_left P bn).multiplicity_pow P,multiplicity_eq_zero.mpr no,
    mul_zero,add_zero]

private theorem supported_multiplicity {ι : Type*} [Fintype ι] (r k t : ι → ℕ)
    (π : ι → G) (prime : ∀ i, (r i).Prime) (distinct : Function.Injective r)
    (N : ∀ i, normZ (π i)=r i) (bound : ∀ i, t i≤2*k i) (i : ι) {g : G}
    (gp : Prime g) (gN : normZ g=r i) :
    multiplicity g (∏ j, TwoPrimeCenter.block (π j) (k j) (t j)) =
      multiplicity g (TwoPrimeCenter.block (π i) (k i) (t i)) := by
  classical
  let w (j : ι) := TwoPrimeCenter.block (π j) (k j) (t j)
  have wN (j : ι) : normZ (w j)=(r j:ℤ)^(2*k j) :=
    TwoPrimeCenter.block_norm (N j) (k j) (bound j)
  have nz (j : ι) : w j≠0 := by
    have pos : (0:ℤ)<r j := by exact_mod_cast (prime j).pos
    intro h
    have E := wN j
    rw [h,show normZ (0:G)=0 by decide] at E
    exact (pow_ne_zero _ pos.ne') E.symm
  rw [multiplicity_product gp Finset.univ w nz]
  apply Finset.sum_eq_single i
  · intro j _ ne
    have cop : IsCoprime g (w j) := by
      apply Binary.cop_gauss
      rw [gN,wN,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
      exact ((Nat.coprime_primes (prime i) (prime j)).mpr (fun H => ne (distinct H.symm))).pow_right _
    exact multiplicity_eq_zero.mpr (fun h => gp.not_isUnit (cop.isUnit_of_dvd h))
  · simp

/-- The two multiplicities at a split prime in the entire column are
the two selected indices, including intermediate and balanced indices. -/
theorem word_multiplicities {ι : Type*} [Fintype ι] (r k : ι → ℕ) (π : ι → G)
    (prime : ∀ i, (r i).Prime) (odd : ∀ i, r i%2=1) (distinct : Function.Injective r)
    (N : ∀ i, normZ (π i)=r i) (idx : ι → Fin 4 → ℕ)
    (bound : ∀ i j, idx i j≤2*k i) (i : ι) (j : Fin 4) :
    multiplicity (π i) (columnWords π k idx j)=idx i j ∧
    multiplicity (star (π i)) (columnWords π k idx j)=2*k i-idx i j := by
  have pg := gaussian_prime_of_norm (prime i) (N i)
  have nbar : normZ (star (π i))=r i := (normZ_star _).trans (N i)
  have pb := gaussian_prime_of_norm (prime i) nbar
  have prim : EFEComposite.Primitive (π i) := by
    simpa using primitive_gaussian_power (prime i) (odd i) (N i) 1
  have cop := Binary.cop_conj prim (N i ▸ StageTwo.odd_prime (odd i) : Odd (normZ (π i)))
  constructor
  · rw [columnWords,supported_multiplicity r k (fun i => idx i j) π prime distinct N
      (fun i => bound i j) i pg (N i),TwoPrimeCenter.block]
    exact pure_multiplicity pg (fun h => pg.not_isUnit (cop.isUnit_of_dvd h)) pb.ne_zero _ _
  · rw [columnWords,supported_multiplicity r k (fun i => idx i j) π prime distinct N
      (fun i => bound i j) i pb nbar,TwoPrimeCenter.block,mul_comm]
    exact pure_multiplicity pb (fun h => pb.not_isUnit (cop.symm.isUnit_of_dvd h)) pg.ne_zero _ _

theorem word_phase_exponent {ι : Type*} [Fintype ι] (r k : ι → ℕ) (π : ι → G)
    (prime : ∀ i, (r i).Prime) (odd : ∀ i, r i%2=1) (distinct : Function.Injective r)
    (N : ∀ i, normZ (π i)=r i) (idx : ι → Fin 4 → ℕ)
    (bound : ∀ i j, idx i j≤2*k i) (i : ι) (j : Fin 4) :
    GlobalQuartet.phaseExponent (π i) (columnWords π k idx j)=2*((idx i j:ℤ)-k i) := by
  obtain ⟨L,R⟩ := word_multiplicities r k π prime odd distinct N idx bound i j
  rw [GlobalQuartet.phaseExponent_conjugate,L,R]
  have B := bound i j
  omega

theorem columnWords_ne_zero {ι : Type*} [Fintype ι] (r k : ι → ℕ) (π : ι → G)
    (prime : ∀ i, (r i).Prime) (N : ∀ i, normZ (π i)=r i) (idx : ι → Fin 4 → ℕ)
    (j : Fin 4) : columnWords π k idx j≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have g : π i≠0 := (gaussian_prime_of_norm (prime i) (N i)).ne_zero
  have b : star (π i)≠0 := by simpa using g
  exact mul_ne_zero (pow_ne_zero _ g) (pow_ne_zero _ b)

#print axioms word_multiplicities
#print axioms word_phase_exponent
end MagicSquareCenter.PhaseRelations
