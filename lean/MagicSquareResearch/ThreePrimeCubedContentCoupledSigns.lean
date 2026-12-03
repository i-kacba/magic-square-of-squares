import MagicSquareResearch.ThreePrimeCubedContentRemaining
import MagicSquareResearch.ThreePrimeSharedEdgeBridge
import MagicSquareResearch.OffsetProductOverlapFive

/-! Signed projection equations for the two local moduli on one board. -/
namespace ThreePrimeResidual.CubedContent.Coupled
open MagicSquareCenter Physical Physical.Binary
open StageFive

def signedOffsets (W : Fin 4 → G) (σ : Fin 4 → Bool) (j : Fin 4) : ℤ :=
  signI (σ j) * offset (W j)

def Both (d : Fin 4 → ℤ) : Prop :=
  d 2 = d 0 + d 1 ∧ d 3 = d 0 - d 1

/-- Both integral equations have a single sign vector, before any reduction. -/
theorem signed_layout {W : Fin 4 → G}
    (L : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3))) :
    ∃ σ, Both (signedOffsets W σ) := by
  obtain ⟨x,y,h0,h1,h2,h3⟩ := L
  have pick (a b : ℤ) (h : PM a b) : ∃ t : Bool, signI t*a=b := by
    rcases h with E|E
    · exact ⟨false,by simp [signI,E]⟩
    · exact ⟨true,by simp [signI,E]⟩
  obtain ⟨s0,H0⟩ := pick _ _ (pm_symm h0)
  obtain ⟨s1,H1⟩ := pick _ _ (pm_symm h1)
  obtain ⟨s2,H2⟩ := pick _ _ h2
  obtain ⟨s3,H3⟩ := pick _ _ h3
  exact ⟨![s0,s1,s2,s3],by exact ⟨H2.trans (congrArg₂ (·+·) H0 H1).symm,
    H3.trans (congrArg₂ (·-·) H0 H1).symm⟩⟩

/-- The coefficients of the free corner after deleting a zero direction. -/
def coefficient : Fin 4 → Fin 4 → ℤ :=
  ![![0,1,1,-1], ![1,0,1,1], ![1,-1,0,2], ![1,1,2,0]]

def weight (m j : Fin 4) : ℤ := |coefficient m j|

def freeCorner (m : Fin 4) : Fin 4 := if m=0 then 1 else 0

def skew (m i j : Fin 4) : Bool := decide (weight m i ≠ weight m j)

theorem weight_choices {m j : Fin 4} (h : j≠m) :
    weight m j=1 ∨ weight m j=2 := by
  fin_cases m <;> fin_cases j <;> first | contradiction | decide

private theorem residue_eq {A : Type*} [CommRing A] {d : Fin 4 → ℤ} (H : Both d)
    {m : Fin 4} (kill : (d m:A)=0) (j : Fin 4) :
    (d j:A) = (coefficient m j:A) * (d (freeCorner m):A) := by
  have plus : (d 2:A)=(d 0:A)+(d 1:A) := by simpa only [Int.cast_add] using congrArg (fun z : ℤ => (z:A)) H.1
  have minus : (d 3:A)=(d 0:A)-(d 1:A) := by simpa only [Int.cast_sub] using congrArg (fun z : ℤ => (z:A)) H.2
  have two : (⟨2, by decide⟩:Fin 4)=2 := rfl
  have three : (⟨3, by decide⟩:Fin 4)=3 := rfl
  fin_cases m
  · have K : (d 0:A)=0 := kill
    fin_cases j <;> norm_num [coefficient,freeCorner,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> try simp only [two,three]
    · exact K
    · simpa only [K,zero_add] using plus
    · simpa only [K,zero_sub] using minus
  · have K : (d 1:A)=0 := kill
    fin_cases j <;> norm_num [coefficient,freeCorner,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> try simp only [two,three]
    · exact K
    · simpa only [K,add_zero] using plus
    · simpa only [K,sub_zero] using minus
  · have K : (d 2:A)=0 := kill
    have R : (d 1:A)=-(d 0:A) := by linear_combination K-plus
    fin_cases j <;> norm_num [coefficient,freeCorner,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> try simp only [two,three]
    · exact R
    · exact K
    · linear_combination minus-R
  · have K : (d 3:A)=0 := kill
    fin_cases j <;> norm_num [coefficient,freeCorner,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> try simp only [two,three]
    · linear_combination minus-K
    · linear_combination plus+minus-K
    · exact K

/-- At every modulus killing a marked offset, the same signed offsets
obey the full coefficient table. The deletions can be distinct. -/
theorem all_projections {W : Fin 4 → G} {σ : Fin 4 → Bool} (H : Both (signedOffsets W σ))
    (q r : ℕ) {m n : Fin 4} (hq : (q:ℤ) ∣ offset (W m)) (hr : (r:ℤ) ∣ offset (W n)) :
    let d := signedOffsets W σ
    (∀ j, (d j:ZMod q)=(coefficient m j:ZMod q)*(d (freeCorner m):ZMod q)) ∧
    (∀ j, (d j:ZMod r)=(coefficient n j:ZMod r)*(d (freeCorner n):ZMod r)) := by
  have Q : (signedOffsets W σ m:ZMod q)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_mul_of_dvd_right hq _)
  have R : (signedOffsets W σ n:ZMod r)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_mul_of_dvd_right hr _)
  exact ⟨residue_eq H Q,residue_eq H R⟩

private theorem offset_conj (b : Bool) (z : G) :
    offset (ContentCensus.conjugate b z)=signI b*offset z := by
  cases b <;> simp [ContentCensus.conjugate,signI,offset,←star_pow,Zsqrtd.im_star]

/-- The sign change on a conjugated word and the sign of the physical
coefficient are both retained before passing to the unsigned bound. -/
theorem pair_projection {W : Fin 4 → G} {σ : Fin 4 → Bool} (H : Both (signedOffsets W σ))
    {s : ℕ} {m i j : Fin 4} (dv : (s:ℤ) ∣ offset (W m)) (fi fj : Bool) :
    PM ((weight m j:ZMod s)*(offset (ContentCensus.conjugate fi (W i)):ZMod s))
      ((weight m i:ZMod s)*(offset (ContentCensus.conjugate fj (W j)):ZMod s)) := by
  let d := signedOffsets W σ
  have kill : (d m:ZMod s)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_mul_of_dvd_right dv _)
  have rel (b : Bool) (k : Fin 4) :
      PM (offset (ContentCensus.conjugate b (W k)):ZMod s)
        ((weight m k:ZMod s)*(d (freeCorner m):ZMod s)) := by
    have E := residue_eq H kill k
    change ((signI (σ k)*offset (W k):ℤ):ZMod s) =
      (coefficient m k:ZMod s)*(d (freeCorner m):ZMod s) at E
    rw [Int.cast_mul] at E
    have WI : PM (coefficient m k) (weight m k) := abs_eq_abs.mp (by simp [weight])
    rw [offset_conj,Int.cast_mul]
    rcases WI with ht|ht <;> rw [ht] at E <;> cases b <;> cases h : σ k <;>
      simp only [signI,h,if_true,Bool.false_eq_true,if_false,Int.cast_neg,Int.cast_one,
        neg_mul,one_mul] at E ⊢ <;> unfold PM <;> grind
  rcases rel fi i with hi|hi <;> rcases rel fj j with hj|hj <;> rw [hi,hj]
  · left; ring
  · right; ring
  · right; ring
  · left; ring

#print axioms signed_layout
#print axioms all_projections
#print axioms pair_projection
end ThreePrimeResidual.CubedContent.Coupled
