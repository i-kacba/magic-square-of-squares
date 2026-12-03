import MagicSquareResearch.MixedPairResultantHeight
import MagicSquareResearch.SquarefreeDoublePair
import MagicSquareResearch.CenterOffsetDenominatorProfile

/-! The mixed resultant and its size bound on the two full row groups of
a physical squarefree rank-three grid. -/
namespace MagicSquareCenter.SquarefreeDoublePair
open ThreePrimeResidual GaussianWords PhaseRelations
open OffsetDenominator.Profile

def FullDivisorTest (k : ℕ) : Prop :=
  ∃ r t : ℚ, r≠0 ∧ t≠0 ∧ r^2+t^2=1 ∧
    IsSquare (4*r^4-12*r^3-15*r^2+12*r+12) ∧ k.Coprime r.den ∧
    (k:ℤ)^4∣mixedLeftCubic r.num (r.den:ℤ)*mixedRightCubic r.num (r.den:ℤ) ∧
    k^4≤255*r.den^6

private theorem positive_divisor_test {e k : ℕ} (he : e≠0) (ke : k∣e) {a b : ℤ}
    (T : PositiveMixedTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2))
    (regular : ∀ p : ℕ, p.Prime → p∣k → p≠2 ∧ ¬(p:ℤ)∣a ∧ ¬(p:ℤ)∣b ∧ ¬(p:ℤ)∣a+b) :
    FullDivisorTest k := by
  obtain ⟨P,S,Q⟩ := T
  obtain ⟨C,V⟩ := mixed_full_divisor_resultant he P S ke regular
  exact ⟨P.r,P.t,P.rne,P.tne,P.circle,Q,C,V,mixed_full_divisor_bound he P S ke regular⟩

private theorem layout_divisor_test {e k : ℕ} {a b : ℤ} (he : e≠0) (ke : k∣e)
    (regular : ∀ p : ℕ, p.Prime → p∣k → p≠2 ∧ ∀ j, ¬(p:ℤ)∣directions a b j)
    {i j : Fin 4} (T : MixedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j) :
    FullDivisorTest k := by
  let x := (a:ℚ)/(e:ℚ)^2
  let y := (b:ℚ)/(e:ℚ)^2
  have direct (t : PositiveMixedTest x y) : FullDivisorTest k := by
    apply positive_divisor_test he ke t
    intro p hp pk
    obtain ⟨po,R⟩ := regular p hp pk
    exact ⟨po,R 0,R 1,R 2⟩
  have reflected (t : PositiveMixedTest x (-y)) : FullDivisorTest k := by
    apply positive_divisor_test he ke (a:=a) (b:= -b) (by simpa only [x,y,Int.cast_neg,neg_div] using t)
    intro p hp pk
    obtain ⟨po,R⟩ := regular p hp pk
    exact ⟨po,R 0,fun h => R 1 (dvd_neg.mp h),by simpa [sub_eq_add_neg,directions] using R 3⟩
  have swapped (t : PositiveMixedTest y x) : FullDivisorTest k := by
    apply positive_divisor_test he ke t
    intro p hp pk
    obtain ⟨po,R⟩ := regular p hp pk
    exact ⟨po,R 1,R 0,by simpa [directions,add_comm] using R 2⟩
  have crossed (t : PositiveMixedTest y (-x)) : FullDivisorTest k := by
    apply positive_divisor_test he ke (a:=b) (b:= -a) (by simpa only [x,y,Int.cast_neg,neg_div] using t)
    intro p hp pk
    obtain ⟨po,R⟩ := regular p hp pk
    refine ⟨po,R 1,fun h => R 0 (dvd_neg.mp h),?_⟩
    rw [show b + -a = -(a-b) by ring,dvd_neg]
    exact R 3
  fin_cases i <;> fin_cases j
  all_goals first | exact direct T | exact reflected T | exact swapped T | exact crossed T | exact False.elim T

/-- All full primes share a single rational parameter, and their entire
product satisfies the fourth-power divisibility and height bound. -/
theorem rank_three_full_resultant {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (B : Fin 4 → ℕ), Grouped e a b σ B ∧ FullDivisorTest (B 2*B 3) := by
  obtain ⟨_,σ,sg,K,_,_,T⟩ := residual_mixed_layout he sf prim distinct sq π idx norm bound fit rank
  obtain ⟨F,_,_,G⟩ := fixed_normal_groups he sf prim distinct sq π idx norm bound fit σ sg K
  let B := primeGroup F
  have ke : B 2*B 3 ∣ e := by
    rw [←G.center,Fin.prod_univ_four]
    exact ⟨B 0*B 1,by change B 0*B 1*B 2*B 3=B 2*B 3*(B 0*B 1); ring⟩
  refine ⟨σ,B,G,layout_divisor_test he.ne' ke ?_ T⟩
  intro p hp pk
  have residue := primitive_center_prime_mod_four hp (pk.trans ke) prim sq
  refine ⟨by omega,?_⟩
  intro j hj
  rcases hp.dvd_mul.mp pk with h|h
  · exact G.full_avoids (t:=2) (by decide) hp h j (Int.natCast_dvd.mp hj)
  · exact G.full_avoids (t:=3) (by decide) hp h j (Int.natCast_dvd.mp hj)

#print axioms rank_three_full_resultant
end MagicSquareCenter.SquarefreeDoublePair
