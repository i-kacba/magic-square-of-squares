import MagicSquareResearch.EdgeBinaryQuarticBlocks
import MagicSquareResearch.AllDepthTripleLightDivisor

/-! A physical sign block supplies a common one-sided Gaussian divisor. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open AllDepthTripleLight

private theorem full_depth {k x y : ℕ} (kp : 0 < k)
    (hx : x=0 ∨ x=2*k) (hy : y=0 ∨ y=2*k) :
    onSide (decide (x ≠ 0)) (decide (decide (x=0) = decide (y=0))) k y = 2*k := by
  have hn : 2*k ≠ 0 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [onSide,hx,hy,hn]

/-- At the original center height, deleting the balanced edge gives a strict
bound on each full physical block of complementary primes. -/
theorem physical_sign_block_bound {f : ℕ} {a b : ℤ} (fp : 0 < f) (no5 : ¬ 5 ∣ f) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (prim : Primitive (grid ((e : ℤ)^2) a b))
      (inj : (grid ((e : ℤ)^2) a b).Injective2)
      (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
      (fixed : |normalizedCorner e (a+b)|=24/25)
      (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ i, normZ (π i) = (i : ℕ)) → (∀ i j, idx i j ≤ 2*e.factorization i) →
      (∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|) →
      ∀ s, (signBlock (endpointClass he fe idx 3) s)^4 < 75*f^2 := by
  classical
  intro e he fe prim inj sq fixed π idx norm bound fit s
  let label := endpointClass he fe idx 3
  let L : f.primeFactors ↪ e.primeFactors :=
    ⟨liftPrime he fe, fun _ _ h => Subtype.val_injective (congrArg (fun i : e.primeFactors => (i : ℕ)) h)⟩
  let T := Finset.univ.filter (fun i => label i = s)
  let d (i : e.primeFactors) := if i ∈ T.map L then 2*e.factorization i else 0
  let r (i : e.primeFactors) := decide (idx i 0 ≠ 0)
  let c : Fin 4 → Bool := ![true,s.1,false,s.2]
  have np (i : f.primeFactors) : ¬ (i : ℕ) ∣ 5 := by
    obtain ⟨ip,pf,_⟩ := Nat.mem_primeFactors.mp i.property
    intro h
    exact no5 (((Nat.prime_dvd_prime_iff_eq ip (by decide : Nat.Prime 5)).mp h) ▸ pf)
  have ex (i : f.primeFactors) : e.factorization (L i) = f.factorization i := by
    change (5*f).factorization (i : ℕ)=f.factorization i
    rw [Nat.factorization_mul (by decide) fp.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (np i), zero_add]
  have den : offsetDens e a b 2 = (5:ℕ)^2 :=
    EdgeBinaryDenominator.den_of_24_25 (by simpa [directions] using fixed)
  have enough (l : e.primeFactors) (j : Fin 4) (ne : j ≠ 2) :
      d l ≤ onSide (r l) (c j) (e.factorization l) (idx l j) := by
    by_cases mem : l ∈ T.map L
    · obtain ⟨i,im,rfl⟩ := Finset.mem_map.mp mem
      have tag : label i = s := (Finset.mem_filter.mp im).2
      have ends := (EdgeBinaryDenominator.complementary_indices_at_edge he prim inj sq den
        π idx norm bound fit (L i) (np i)).2
      have kp := BinaryDepthPhase.depth_pos he (L i)
      have hd : c j = decide (decide (idx (L i) 0=0) = decide (idx (L i) j=0)) := by
        fin_cases j
        · simp [c]
        · exact (congrArg Prod.fst tag).symm
        · exact (ne rfl).elim
        · exact (congrArg Prod.snd tag).symm
      have lm : L i ∈ T.map L := Finset.mem_map.mpr ⟨i,im,rfl⟩
      simp only [d, if_pos lm, r, hd]
      exact (full_depth kp (ends 0 (by decide)) (ends j ne)).ge
    · simp only [d, if_neg mem, Nat.zero_le]
  have prod : (∏ i : e.primeFactors, (i : ℕ)^d i) = (signBlock label s)^2 := by
    calc
      _ = ∏ i ∈ T.map L, (i : ℕ)^(2*e.factorization i) := by
        simp only [d, pow_ite, pow_zero]
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∏ i ∈ T, (i : ℕ)^(2*f.factorization i) := by
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl (fun i _ => by rw [ex]; rfl)
      _ = (signBlock label s)^2 := by
        rw [signBlock, ← Finset.prod_pow]
        exact Finset.prod_congr rfl (fun i _ => by rw [←pow_mul, Nat.mul_comm])
  have cap := divisor_bound he prim inj sq π idx norm bound fit 2 r c d enough
  rw [prod] at cap
  have H : (signBlock label s : ℤ)^4 < 75*(f:ℤ)^2 := by
    change ((↑((signBlock label s)^2) : ℤ))^2 < 3*(↑(5*f : ℕ):ℤ)^2 at cap
    push_cast at cap
    calc
      _ = ((signBlock label s : ℤ)^2)^2 := by ring
      _ < 3*(5*(f:ℤ))^2 := cap
      _ = _ := by ring
  exact_mod_cast H

#print axioms physical_sign_block_bound

end MagicSquareCenter.EdgeBinaryQuartic
