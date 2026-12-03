import MagicSquareResearch.MixedDescentNorm
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.NumberTheory.RamificationInertia.Valuation

/-! Local parity of a relative norm through prime ideal factorization. -/
namespace MagicSquareCenter.MixedKummerRelative

open IsDedekindDomain NumberField
open scoped NumberField nonZeroDivisors BigOperators
noncomputable section

private theorem ideal_count_even {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a : 𝓞 L} (an : a≠0)
    (H : IsSquare (w.valuation L (a:L))) :
    Even ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) := by
  obtain ⟨b,hb⟩ := H.exists_sq
  rw [w.valuation_of_algebraMap,w.intValuation_if_neg an] at hb
  have E := congrArg WithZero.log hb
  rw [WithZero.log_exp,WithZero.log_pow] at E
  refine ⟨-WithZero.log b,?_⟩
  simp only [two_nsmul] at E
  omega

private theorem square_of_ideal_count_even {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (an : a≠0)
    (H : Even (FractionalIdeal.count K v (Ideal.span {a} : Ideal (𝓞 K)))) :
    IsSquare (v.valuation K (a:K)) := by
  have nz : (Ideal.span {a} : Ideal (𝓞 K))≠0 := by simpa using an
  rw [v.valuation_of_algebraMap,v.intValuation_if_neg an]
  rw [FractionalIdeal.count_coe K v nz] at H
  obtain ⟨n,hn⟩ := H
  refine (isSquare_iff_exists_sq _).mpr ⟨WithZero.exp (-n),?_⟩
  rw [hn,neg_add,WithZero.exp_add,pow_two]

private theorem even_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (H : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi IH =>
    rw [Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).add (IH fun j hj => H j (Finset.mem_insert_of_mem hj))

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

private theorem integral_norm_parity (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 L)
    (S : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      IsSquare (w.valuation L (a:L))) :
    IsSquare (v.valuation K (Algebra.norm K (a:L))) := by
  classical
  by_cases an : a=0
  · subst a
    simp
  let I : Ideal (𝓞 L) := Ideal.span {a}
  let ρ := Ideal.relNorm (𝓞 K) (S:=𝓞 L)
  let n (w : HeightOneSpectrum (𝓞 L)) :=
    (Associates.mk w.asIdeal).count (Associates.mk I).factors
  have In : I≠0 := by simpa [I] using an
  let s := (Ideal.hasFiniteMulSupport In).toFinset
  have prod : ρ I = ∏ w ∈ s, ρ (w.asIdeal^n w) := by
    have H := congrArg ρ (Ideal.finprod_heightOneSpectrum_factorization In).symm
    rw [finprod_def,dif_pos (Ideal.hasFiniteMulSupport In),map_prod] at H
    exact H
  have norm_ne (w : HeightOneSpectrum (𝓞 L)) :
      (ρ (w.asIdeal^n w):FractionalIdeal (𝓞 K)⁰ K)≠0 := by
    apply FractionalIdeal.coeIdeal_ne_zero.mpr
    change Ideal.relNorm (𝓞 K) (w.asIdeal^n w)≠⊥
    exact fun H => (pow_ne_zero _ w.ne_bot) (Ideal.relNorm_eq_bot_iff.mp H)
  have parity (w : HeightOneSpectrum (𝓞 L)) :
      Even (FractionalIdeal.count K v (ρ (w.asIdeal^n w))) := by
    let p : HeightOneSpectrum (𝓞 K) :=
      ⟨w.asIdeal.under (𝓞 K), Ideal.IsPrime.under _ _, Ideal.under_ne_bot _ w.ne_bot⟩
    let _ : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    change Even (FractionalIdeal.count K v ((Ideal.relNorm (𝓞 K) (w.asIdeal^n w) :
      Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    rw [map_pow,Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal p.asIdeal,←pow_mul,
      FractionalIdeal.coeIdeal_pow,FractionalIdeal.count_pow,FractionalIdeal.count_maximal]
    by_cases E : p=v
    · have h : w.asIdeal.LiesOver v.asIdeal := E ▸ (inferInstance : w.asIdeal.LiesOver p.asIdeal)
      obtain ⟨k,hk⟩ := ideal_count_even w an (S w h)
      have hk' : (n w:ℤ)=k+k := hk
      simp only [E,if_true,mul_one,Nat.cast_mul,hk']
      exact ⟨(w.asIdeal.inertiaDeg (𝓞 K):ℤ)*k,by ring⟩
    · simp [E]
  have C : Even (FractionalIdeal.count K v (ρ I)) := by
    rw [prod]
    change Even (FractionalIdeal.count K v
      (FractionalIdeal.coeIdealHom ((𝓞 K)⁰) K (∏ w ∈ s, ρ (w.asIdeal^n w))))
    rw [map_prod,FractionalIdeal.count_prod]
    · exact even_finset_sum _ _ (fun w _ => parity w)
    · exact fun w _ => norm_ne w
  have normI : ρ I=Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 L) a} :=
    Ideal.relNorm_singleton (𝓞 K) a
  rw [normI] at C
  have N : (Algebra.intNorm (𝓞 K) (𝓞 L) a:K)=Algebra.norm K (a:L) :=
    Algebra.algebraMap_intNorm (K:=K) (L:=L) a
  have Nn : Algebra.intNorm (𝓞 K) (𝓞 L) a≠0 := by
    intro H
    rw [H] at N
    have nz : Algebra.norm K (a:L)≠0 := Algebra.norm_ne_zero_iff.mpr (by simpa using an)
    exact nz (by simpa using N.symm)
  rw [←N]
  exact square_of_ideal_count_even v Nn C

/-- At a given prime downstairs, only the primes above it contribute to the
relative norm. Even adic exponents at all those primes stay even under the
norm, also for nonintegral elements. -/
theorem norm_parity (v : HeightOneSpectrum (𝓞 K)) (z : L)
    (S : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      IsSquare (w.valuation L z)) :
    IsSquare (v.valuation K (Algebra.norm K z)) := by
  obtain ⟨a,b,hb,hz⟩ := IsFractionRing.div_surjective (𝓞 L) z
  have bn : (b:L)≠0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have E : ((a*b:𝓞 L):L)=z*(b:L)^2 := by
    change (↑a:L)*(↑b:L)=z*(b:L)^2
    rw [←hz]
    field_simp [bn]
  have H := integral_norm_parity v (a*b) (fun w hov => by
    rw [E,map_mul,map_pow]
    exact (S w hov).mul ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩))
  obtain ⟨q,hq⟩ := H.exists_sq
  rw [E,map_mul,map_pow,map_mul,map_pow] at hq
  have nz : v.valuation K (Algebra.norm K (b:L))≠0 :=
    (v.valuation K).ne_zero_iff.mpr ((Algebra.norm_ne_zero_iff).mpr bn)
  exact (isSquare_iff_exists_sq _).mpr ⟨q/v.valuation K (Algebra.norm K (b:L)),by
    rw [div_pow,eq_div_iff (pow_ne_zero _ nz)]
    exact hq⟩

#print axioms norm_parity

end
end MagicSquareCenter.MixedKummerRelative
