import MagicSquareResearch.TripleLightSixAllHalf
import MagicSquareResearch.AllDepthTripleLightDivisor

/-! Transfer from the actual signed rows to their three Gaussian light words. -/
namespace MagicSquareCenter.TripleLightSixAllHalf

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations
open AllDepthTripleLight (side onSide pattern onSide_weight columnSign all_half_three_tags)
open ThreePrimeResidual.SharedCornerBalanced (Fits)

private theorem side_block (r c : Bool) (x : G) {k t : ℕ} (ht : t ≤ 2*k) :
    side c (TwoPrimeCenter.block x k t) =
      TwoPrimeCenter.block (side r x) k (onSide r c k t) := by
  have E : 2*k-(2*k-t)=t := by omega
  cases r <;> cases c <;> simp [side,onSide,TwoPrimeCenter.block,E,star_pow,star_mul] <;> ac_rfl

private theorem abs_side (s : Bool) (z : G) : |offset (side s z)|=|offset z| := by
  cases s <;> simp [side,offset,←star_pow,Zsqrtd.im_star]

private theorem index {t : ℕ} {h o j : Fin 4}
    (E : weight 2 t = pattern h o true j) :
    t = if j=h then 3 else if j=o then 0 else 4 := by
  have L := (div_eq_iff (by norm_num : (2:ℚ)≠0)).mp E
  by_cases J : j=h
  · have T : (t:ℚ)=3 := by norm_num [pattern,J] at L; linarith
    simpa [J] using (show t=3 by exact_mod_cast T)
  · by_cases T : j=o
    · subst j
      simpa [pattern,J] using L
    · have R : (t:ℚ)=4 := by norm_num [pattern,J,T] at L; linarith
      simpa [J,T] using (show t=4 by exact_mod_cast R)

private theorem ordered_fits {e : ℕ} {a b : ℤ}
    (depth : ∀ i : e.primeFactors, e.factorization i = 2)
    (I : Fin 3 ≃ e.primeFactors)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, Fits (columnWords π (fun i => e.factorization i) idx j) a b j)
    (heavy : Fin 4) (sg : Fin 4 → Bool) (tag : e.primeFactors → Fin 4) (r : e.primeFactors → Bool)
    (light : ∀ i, tag i ≠ heavy) (tags : Function.Injective (tag ∘ I))
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) true j) :
    let V (i : Fin 3) := side (r (I i)) (π (I i))
    Fits (lightWord (V 0) (V 1) (V 2)) a b (tag (I 0)) ∧
    Fits (lightWord (V 1) (V 0) (V 2)) a b (tag (I 1)) ∧
    Fits (lightWord (V 2) (V 0) (V 1)) a b (tag (I 2)) ∧
    Fits (heavyWord (V 0) (V 1) (V 2)) a b heavy := by
  classical
  let V (i : Fin 3) := side (r (I i)) (π (I i))
  let c := columnSign heavy sg
  let t (i : Fin 3) (j : Fin 4) := if j=heavy then 3 else if j=tag (I i) then 0 else 4
  have A (i : e.primeFactors) (j : Fin 4) :
      onSide (r i) (c j) (e.factorization i) (idx i j) =
        if j=heavy then 3 else if j=tag i then 0 else 4 := by
    have H := (onSide_weight (r i) (c j) (bound i j)).trans (row i j)
    rw [depth i] at H ⊢
    exact index H
  have W (j : Fin 4) :
      Fits (∏ i : Fin 3, TwoPrimeCenter.block (V i) 2 (t i j)) a b j := by
    let f (i : e.primeFactors) :=
      TwoPrimeCenter.block (side (r i) (π i)) 2
        (if j=heavy then 3 else if j=tag i then 0 else 4)
    have E : side (c j) (columnWords π (fun i => e.factorization i) idx j) =
        ∏ i : Fin 3, TwoPrimeCenter.block (V i) 2 (t i j) := by
      calc
        _ = ∏ i : e.primeFactors, side (c j)
            (TwoPrimeCenter.block (π i) (e.factorization i) (idx i j)) := by
          cases c j <;> simp [side,columnWords,star_prod]
        _ = ∏ i : e.primeFactors, f i := by
          apply Finset.prod_congr rfl
          intro i _
          rw [side_block (r i) (c j) (π i) (bound i j), A, depth]
        _ = _ := (I.prod_comp f).symm
    rw [←E]
    simpa only [Fits,abs_side] using fit j
  have distinctTags {i j : Fin 3} (ne : i ≠ j) : tag (I i) ≠ tag (I j) :=
    fun eq => ne (tags eq)
  have f0 := W (tag (I 0))
  have f1 := W (tag (I 1))
  have f2 := W (tag (I 2))
  have fH := W heavy
  simp only [Fin.prod_univ_three,t,light,if_false,if_true,
    distinctTags (by decide : (0:Fin 3)≠1),distinctTags (by decide : (0:Fin 3)≠2),
    distinctTags (by decide : (1:Fin 3)≠0),distinctTags (by decide : (1:Fin 3)≠2),
    distinctTags (by decide : (2:Fin 3)≠0),distinctTags (by decide : (2:Fin 3)≠1),
    TwoPrimeCenter.block,Nat.reduceMul,Nat.reduceSub,pow_zero,one_mul,mul_one] at f0 f1 f2 fH
  refine ⟨?_,?_,?_,?_⟩
  · convert f0 using 1
    unfold lightWord
    ring
  · convert f1 using 1
    unfold lightWord
    ring
  · convert f2 using 1
    unfold lightWord
    ring
  · convert fH using 1
    unfold heavyWord
    ring

/-- Select any order of the three light directions. The three generators
are the actual prime rows conjugated by the row signs, with the original
column conjugations and all offset sign choices available through Fits. -/
theorem physical_words {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (card : Fintype.card e.primeFactors = 3)
    (depth : ∀ i : e.primeFactors, e.factorization i = 2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ))
    (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, Fits (columnWords π (fun i => e.factorization i) idx j) a b j)
    (heavy : Fin 4) (sg : Fin 4 → Bool) (tag : e.primeFactors → Fin 4) (r : e.primeFactors → Bool)
    (light : ∀ i, tag i ≠ heavy)
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) true j)
    (j : Fin 3 → Fin 4) (jInj : Function.Injective j) (jh : ∀ i, j i ≠ heavy) :
    ∃ (I : Fin 3 ≃ e.primeFactors) (V : Fin 3 → G),
      (∀ i, tag (I i) = j i) ∧ (∀ i, normZ (V i) = (I i:ℕ)) ∧
      Fits (lightWord (V 0) (V 1) (V 2)) a b (j 0) ∧
      Fits (lightWord (V 1) (V 0) (V 2)) a b (j 1) ∧
      Fits (lightWord (V 2) (V 0) (V 1)) a b (j 2) ∧
      Fits (heavyWord (V 0) (V 1) (V 2)) a b heavy := by
  classical
  have hit := all_half_three_tags he distinct π idx bound fit heavy sg tag r light row
  choose i H using fun f : Fin 3 => hit (j f) (jh f)
  have inj : Function.Injective i := fun x y eq => jInj ((H x).symm.trans ((congrArg tag eq).trans (H y)))
  let I := Equiv.ofBijective i ((Fintype.bijective_iff_injective_and_card i).mpr ⟨inj,by simpa using card.symm⟩)
  let V (f : Fin 3) := side (r (I f)) (π (I f))
  have T (f : Fin 3) : tag (I f) = j f := H f
  have N (f : Fin 3) : normZ (V f) = (I f : ℕ) := by
    have E (s : Bool) (x : G) : normZ (side s x) = normZ x := by cases s <;> simp [side,normZ_star]
    exact (E _ _).trans (norm (I f))
  have J : Function.Injective (tag ∘ I) := by
    intro x y h
    apply jInj
    exact (T x).symm.trans (h.trans (T y))
  have F := ordered_fits depth I π idx bound fit heavy sg tag r light J row
  simpa only [T] using
    (show ∃ (K : Fin 3 ≃ e.primeFactors) (U : Fin 3 → G), (∀ i, tag (K i) = j i) ∧
      (∀ i, normZ (U i) = (K i:ℕ)) ∧
      Fits (lightWord (U 0) (U 1) (U 2)) a b (tag (I 0)) ∧
      Fits (lightWord (U 1) (U 0) (U 2)) a b (tag (I 1)) ∧
      Fits (lightWord (U 2) (U 0) (U 1)) a b (tag (I 2)) ∧
      Fits (heavyWord (U 0) (U 1) (U 2)) a b heavy from ⟨I,V,T,N,F⟩)

/-- Select the smallest norm as the third light tag and keep the two
actual integer board equations at its two companions. -/
theorem physical_corner_excluded {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (card : Fintype.card e.primeFactors = 3)
    (depth : ∀ i : e.primeFactors, e.factorization i = 2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ))
    (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, Fits (columnWords π (fun i => e.factorization i) idx j) a b j)
    (heavy : Fin 4) (sg : Fin 4 → Bool) (tag : e.primeFactors → Fin 4) (r : e.primeFactors → Bool)
    (light : ∀ i, tag i ≠ heavy) (corner : heavy.val < 2)
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) true j) : False := by
  classical
  let I := Fintype.equivOfCardEq (α:=Fin 3) (β:=e.primeFactors) (by simpa using card.symm)
  obtain ⟨m,_,min⟩ := Finset.exists_min_image (Finset.univ : Finset e.primeFactors)
    (fun i => (i:ℕ)) ⟨I 0,Finset.mem_univ _⟩
  have select : ∀ h t : Fin 4, t≠h → ∃ j : Fin 3 → Fin 4,
      Function.Injective j ∧ (∀ i, j i≠h) ∧ j 2=t := by decide +kernel
  obtain ⟨j,J,H,T⟩ := select heavy (tag m) (light m)
  obtain ⟨K,V,tagEq,N,F0,F1,_,FH⟩ := physical_words he distinct card depth π idx norm bound fit
    heavy sg tag r light row j J H
  have uniq : Function.Injective tag := by
    intro x y E
    apply K.symm.injective
    apply J
    simpa only [←tagEq,K.apply_symm_apply] using E
  have M : K 2 = m := uniq ((tagEq 2).trans T)
  have ne (i j : Fin 3) (h : i ≠ j) : (K i : ℕ) ≠ (K j : ℕ) :=
    fun H => h (K.injective (Subtype.val_injective H))
  have lt (i : Fin 3) (h : 2 ≠ i) : (K 2 : ℕ) < (K i : ℕ) := by
    apply lt_of_le_of_ne _ (ne 2 i h)
    simpa only [M] using min (K i) (Finset.mem_univ _)
  have P (i : Fin 3) := Nat.mem_primeFactors.mp (K i).property
  have odd (i : Fin 3) : (K i : ℕ) % 2 = 1 := by
    have E := primitive_center_prime_mod_four (P i).1 (P i).2.1 prim sq
    omega
  exact exclude_corner (P 0).1 (P 1).1 (P 2).1 (ne 0 1 (by decide))
    (odd 0) (odd 1) (odd 2) (lt 0 (by decide)) (lt 1 (by decide))
    (N 0) (N 1) (N 2) (H 0) (H 1) corner F0 F1 FH

#print axioms physical_words
#print axioms physical_corner_excluded

end MagicSquareCenter.TripleLightSixAllHalf

