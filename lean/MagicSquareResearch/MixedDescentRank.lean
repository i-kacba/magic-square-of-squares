import MagicSquareResearch.MixedDescentImage
import MagicSquareResearch.MixedCantorLogDisk
import Mathlib.RingTheory.Nakayama

/-! The four descent classes give a common integer multiple for every rational
divisor class, by the determinant form of Nakayama's lemma. -/
namespace MagicSquareCenter.MixedDescentImage
open scoped Pointwise

variable {J : Type*} [AddCommGroup J] [Module.Finite ℤ J] {T P : J}

/-- One nonzero integer takes the entire group into the cyclic group generated
by P. The multiplier can be taken to be twice an odd integer. -/
theorem common_multiplier (C : KummerData J T P) (T2 : 2 • T=0) :
    ∃ r : ℤ, Odd r ∧ ∀ x : J, ∃ s : ℤ, (2*r) • x=s • P := by
  let I : Ideal ℤ := Ideal.span {2}
  let A : Submodule ℤ J := (ℤ ∙ T) ⊔ (ℤ ∙ P)
  let V : Submodule ℤ J := ⊤
  have t : T∈A := (show ℤ ∙ T ≤ A from le_sup_left) (Submodule.mem_span_singleton_self _)
  have p : P∈A := (show ℤ ∙ P ≤ A from le_sup_right) (Submodule.mem_span_singleton_self _)
  have halves : V≤A ⊔ I • V := by
    intro x _
    obtain ⟨z,H⟩ := four_cosets C x
    have H2 : (2:ℤ) • z∈I • V := Submodule.smul_mem_smul
      (Ideal.subset_span (Set.mem_singleton (2:ℤ))) (Submodule.mem_top)
    have h2 : (2:ℕ) • z∈A ⊔ I • V := (show I • V ≤ A ⊔ I • V from le_sup_right) (by simpa only [two_zsmul,two_nsmul] using H2)
    have hT : T∈A ⊔ I • V := (show A≤A ⊔ I • V from le_sup_left) t
    have hP : P∈A ⊔ I • V := (show A≤A ⊔ I • V from le_sup_left) p
    rcases H with h|h|h|h <;> rw [h]
    · exact h2
    · exact add_mem hT h2
    · exact add_mem hP h2
    · exact add_mem (add_mem hT hP) h2
  obtain ⟨r,hr,inSpan⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I:=I)
      (N':=V) (Module.Finite.fg_top : (⊤ : Submodule ℤ J).FG) le_rfl halves
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp hr
  refine ⟨r,⟨k,by omega⟩,?_⟩
  intro x
  have mem : r • x∈A := inSpan (show r • x∈r • V from ⟨x,Submodule.mem_top,rfl⟩)
  obtain ⟨t',ht,p',hp,E⟩ := Submodule.mem_sup.mp mem
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hp
  have zero : (2:ℤ) • T=0 := by simpa only [two_zsmul,two_nsmul] using T2
  refine ⟨2*b,?_⟩
  calc (2*r) • x = (2:ℤ) • (a • T+b • P) := by rw [E,mul_smul]
       _ = (2*b) • P := by rw [smul_add,smul_comm (2:ℤ) a T,zero,smul_zero,zero_add,mul_smul]

theorem common_multiples_in_kernel (C : KummerData J T P) (T2 : 2 • T=0)
    {G : Type*} [AddCommGroup G] (red : J →+ G) (anchor : red.ker)
    (hd : (anchor:J)=40 • P) (B : red.ker) :
    ∃ m n : ℤ, m≠0 ∧ m • B=n • anchor := by
  obtain ⟨r,⟨k,hk⟩,all⟩ := common_multiplier C T2
  obtain ⟨s,hs⟩ := all (B:J)
  have rn : r≠0 := by omega
  have hd' : (anchor:J)=(40:ℤ) • P := by simpa only [ofNat_zsmul] using hd
  refine ⟨40*(2*r),s,by exact mul_ne_zero (by decide) (mul_ne_zero (by decide) rn),Subtype.ext ?_⟩
  change (40*(2*r)) • (B:J)=s • (anchor:J)
  rw [mul_smul,hs,hd',smul_comm]

#print axioms common_multiplier
#print axioms common_multiples_in_kernel
end MagicSquareCenter.MixedDescentImage

namespace MagicSquareCenter.MixedCantorLog
open scoped PowerSeries
open MixedChabautyDisk MixedDescentImage
noncomputable section
local instance primeSevenDescent : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]
local notation "Q₇" => ℚ_[7]

/-- Integration of the descent, Cantor trace and both analytic charts. -/
theorem disk_uniqueness_of_kummer_and_abel {J J₇ : Type*} [AddCommGroup J] [AddCommGroup J₇]
    [Module.Finite ℤ J] (classOf : Chart → J) (red : J →+ J₇)
    (C : KummerData J (classOf branch) (classOf seed)) (H : CantorInterpretation classOf)
    (same : red (classOf eleven)=red (classOf seed)) (log : red.ker →+ (Z₇×Z₇))
    (localLaw : ∀ (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
      (ord branch : Z₇), Q.xOrd-P.xOrd=7*ord →
      (Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c)=7*branch →
      reduceDirection (log (delta classOf red same))=firstOrder P ord branch)
    (affineLaw : ∀ (a b : Z₇) (t W : Z₇⟦X⟧),
      t.constantCoeff=0 →
      Polynomial.aeval t (zeroPolynomial Z₇)=(PowerSeries.X:Z₇⟦X⟧)^2 →
      W*(2*PowerSeries.X)=(PowerSeries.C a+PowerSeries.C b*t)*PowerSeries.derivative Z₇ t →
      ∀ x w : ℚ, w^2=x*MixedPairHalf.D x → 7∣x.num.natAbs →
      ∃ B : red.ker, primitive (coefficients W) (w:Q₇)=
        7*((a*(log B).1+b*(log B).2 : Z₇) : Q₇))
    (infinityLaw : ∀ (a b : Z₇) (t W : Z₇⟦X⟧),
      t.constantCoeff=0 →
      Polynomial.aeval t (infinityPolynomial Z₇)=(PowerSeries.X:Z₇⟦X⟧)^2 →
      W*(2*PowerSeries.X)=(PowerSeries.C (-b)+PowerSeries.C (-a)*t)*PowerSeries.derivative Z₇ t →
      ∀ x w : ℚ, w^2=x*MixedPairHalf.D x → 7∣x.den →
      ∃ B : red.ker, primitive (coefficients W) ((w:Q₇)/(x:Q₇)^3)=
        7*((a*(log B).1+b*(log B).2 : Z₇) : Q₇)) :
    MixedGenusTwo.DiskUniqueness := by
  obtain ⟨D,hD,dir⟩ := normalized_log_forty classOf red H same log localLaw
  have T2 : 2 • classOf branch=0 := by simpa only [two_nsmul] using H.branch_two
  exact disk_uniqueness_of_rank_one_log log D dir
    (common_multiples_in_kernel C T2 red D hD) affineLaw infinityLaw

#print axioms disk_uniqueness_of_kummer_and_abel
end
end MagicSquareCenter.MixedCantorLog
