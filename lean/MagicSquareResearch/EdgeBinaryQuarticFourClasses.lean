import MagicSquareResearch.EdgeBinaryQuarticThreeClassExclusion
import MagicSquareResearch.EdgeBinaryQuarticBlockBound

/-! Full rank and the three-class exclusion give all four sign classes. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual

private def classRow (s : Bool × Bool) : Fin 4 → ℚ :=
  ![1,(signInt s.1:ℚ),0,(signInt s.2:ℚ)]

private theorem endpoint_weight_exact {k t : ℕ} (kp : 0 < k)
    (ends : t=0 ∨ t=2*k) : weight k t= -(signInt (decide (t=0)):ℚ) := by
  have K : (k:ℚ)≠0 := by exact_mod_cast kp.ne'
  rcases ends with rfl|rfl
  · simp [weight,signInt,K]
  · have nk : 2*k ≠ 0 := by omega
    simp [weight,signInt,nk]
    field_simp [K]; ring

private theorem signed_compare (s t : Bool) :
    -(signInt s:ℚ)*(signInt (decide (s=t)):ℚ) = -(signInt t:ℚ) := by
  cases s <;> cases t <;> norm_num [signInt]

theorem physical_rank_le_class_count {f : ℕ} (fp : 0 < f) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ i : f.primeFactors, let p := liftPrime he fe i
        idx p 2 = e.factorization p ∧
        ∀ j, j ≠ 2 → idx p j = 0 ∨ idx p j = 2*e.factorization p) →
      (valuationMatrix e idx).rank ≤ (Finset.univ.image (endpointClass he fe idx 3)).card+1 := by
  classical
  intro e he fe idx ends
  let M := valuationMatrix e idx
  let label := endpointClass he fe idx 3
  let used := Finset.univ.image label
  let five : e.primeFactors := ⟨5,Nat.mem_primeFactors.mpr ⟨by decide,dvd_mul_right 5 f,he.ne'⟩⟩
  let rows := insert (M five) (used.image classRow)
  have each (i : f.primeFactors) :
      M (liftPrime he fe i) = -(signInt (decide (idx (liftPrime he fe i) 0=0)):ℚ) • classRow (label i) := by
    let p := liftPrime he fe i
    have kpos := BinaryDepthPhase.depth_pos he p
    have E (j : Fin 4) (ne : j ≠ 2) := endpoint_weight_exact kpos ((ends i).2 j ne)
    funext j
    fin_cases j
    · change weight (e.factorization p) (idx p 0) = -(signInt (decide (idx p 0=0)):ℚ)*1
      simpa only [mul_one] using E 0 (by decide)
    · change weight (e.factorization p) (idx p 1)=_ 
      rw [E 1 (by decide)]
      exact (signed_compare (decide (idx p 0=0)) (decide (idx p 1=0))).symm
    · change weight (e.factorization p) (idx p 2)=_
      have hh : idx p 2=e.factorization p := (ends i).1
      rw [hh]
      simp [weight,classRow]
    · change weight (e.factorization p) (idx p 3)=_
      rw [E 3 (by decide)]
      exact (signed_compare (decide (idx p 0=0)) (decide (idx p 3=0))).symm
  have incl : Submodule.span ℚ (Set.range M) ≤ Submodule.span ℚ (rows : Set (Fin 4 → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    obtain ⟨pl,ld,_⟩ := Nat.mem_primeFactors.mp l.property
    by_cases h : (l:ℕ)=5
    · have eq : l=five := Subtype.val_injective h
      rw [eq]
      exact Submodule.subset_span (Finset.mem_insert_self _ _)
    · have lf : (l:ℕ)∣f := ((pl.dvd_mul.mp ld).resolve_left (fun d => h
        ((Nat.prime_dvd_prime_iff_eq pl (by decide : Nat.Prime 5)).mp d)))
      let i : f.primeFactors := ⟨l,Nat.mem_primeFactors.mpr ⟨pl,lf,fp.ne'⟩⟩
      have eq : l=liftPrime he fe i := Subtype.val_injective rfl
      rw [eq,each]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  change M.rank ≤ used.card+1
  rw [Matrix.rank_eq_finrank_span_row]
  calc
    _ ≤ Module.finrank ℚ (Submodule.span ℚ (rows : Set (Fin 4 → ℚ))) := Submodule.finrank_mono incl
    _ ≤ rows.card := finrank_span_finset_le_card _
    _ ≤ (used.image classRow).card+1 := Finset.card_insert_le _ _
    _ ≤ used.card+1 := Nat.succ_le_succ (Finset.card_image_le)

set_option maxHeartbeats 600000 in
/-- Every signed physical word factorization on the oriented primitive
board contains each sign class. The same factorization supplies the
positive, pairwise coprime blocks at full depth. -/
theorem primitive_four_sign_classes {f : ℕ} {a b : ℤ} (fp : 0 < f)
    (edge : a+b=24*(f : ℤ)^2) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (prim : Primitive (grid ((e : ℤ)^2) a b))
      (inj : (grid ((e : ℤ)^2) a b).Injective2)
      (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
      (w u : Fin 4 → G) (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ j, normZ (w j) = (e : ℤ)^2) →
      (∀ j, offset (w j) = directions a b j) →
      (∀ i, normZ (π i) = (i : ℕ)) → (∀ i j, idx i j ≤ 2*e.factorization i) →
      (∀ j, (u j).norm.natAbs = 1 ∧ w j = u j * columnWords π (fun i => e.factorization i) idx j) →
      let label := endpointClass he fe idx 3
      let F := signBlock label
      Function.Surjective label ∧
      (∀ i : f.primeFactors, let p := liftPrime he fe i
        idx p 2 = e.factorization p ∧
        ∀ j, j ≠ 2 → idx p j = 0 ∨ idx p j = 2*e.factorization p) ∧
      (∏ t, F t) = f ∧ Pairwise (fun i j => (F i).Coprime (F j)) ∧
      ∀ s, 1 < F s ∧ (F s)^4 < 75*f^2 := by
  classical
  intro e he fe prim inj sq w u π idx wn off norm bound words label F
  have f0 : (f : ℚ) ≠ 0 := by exact_mod_cast fp.ne'
  have fixed : |normalizedCorner e (a+b)|=24/25 := by
    rw [normalizedCorner,edge]
    have E : (e : ℚ) = 5*(f : ℚ) := by dsimp [e]; push_cast; ring
    rw [E]
    push_cast
    rw [show 24*(f:ℚ)^2/(5*f)^2=24/25 by field_simp [f0]; ring, abs_of_pos (by norm_num)]
  have pair : EdgePole.EdgePair a b (a+b) (a-b) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨_,no5⟩ := EdgePole.primitive_fifth_support fp prim sq pair fixed
  have fit (j) : |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j| := by
    rw [← abs_offset_unit_mul (words j).1, ← (words j).2, off]
  have den : offsetDens e a b 2 = (5:ℕ)^2 :=
    EdgeBinaryDenominator.den_of_24_25 (by simpa [directions] using fixed)
  have ends (i : f.primeFactors) : let p := liftPrime he fe i
      idx p 2 = e.factorization p ∧ ∀ j, j ≠ 2 → idx p j = 0 ∨ idx p j = 2*e.factorization p := by
    have np : ¬ (i : ℕ) ∣ 5 := by
      intro d
      obtain ⟨hp,pf,_⟩ := Nat.mem_primeFactors.mp i.property
      exact no5 (((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp d) ▸ pf)
    exact EdgeBinaryDenominator.complementary_indices_at_edge he prim inj sq den π idx norm bound fit _ np
  have rank := (EdgeBinaryDenominator.binary_rank_of_edge he prim inj sq (Or.inl rfl) den
    (by exact Nat.prime_five.squarefree)
    (fun p pp pd => by rw [(Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp pd])
    π idx norm bound fit).2
  have lower := physical_rank_le_class_count fp idx ends
  have ne := primitive_edge_not_three_classes fp edge prim inj sq w u π idx wn off norm bound words
  let S := Finset.univ.image label
  have upper : S.card ≤ 4 := by simpa [S] using Finset.card_le_univ (s:=S)
  have card : S.card=4 := by
    change (valuationMatrix e idx).rank ≤ S.card+1 at lower
    change S.card ≠ 3 at ne
    omega
  have full : S=Finset.univ := Finset.eq_univ_of_card S (by simpa using card)
  have surj (s : Bool × Bool) : ∃ i, label i=s := by
    have mem : s∈S := full ▸ Finset.mem_univ s
    obtain ⟨i,_,tag⟩ := Finset.mem_image.mp mem
    exact ⟨i,tag⟩
  refine ⟨surj,ends,sign_block_product fp label,sign_blocks_pairwise fp label,?_⟩
  intro s
  obtain ⟨i,tag⟩ := surj s
  have hp := (Nat.mem_primeFactors.mp i.property).1
  have d := (prime_dvd_sign_block fp hp label s).mpr ⟨i,rfl,tag⟩
  have Fp : 0 < F s := by
    change 0 < signBlock label s
    unfold signBlock
    exact Finset.prod_pos (fun l _ => pow_pos (Nat.mem_primeFactors.mp l.property).1.pos _)
  exact ⟨hp.one_lt.trans_le (Nat.le_of_dvd Fp d),
    physical_sign_block_bound fp no5 prim inj sq fixed π idx norm bound fit s⟩

#print axioms primitive_four_sign_classes

end MagicSquareCenter.EdgeBinaryQuartic
