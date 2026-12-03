import MagicSquareResearch.Edge01MordellWeilSum
import MagicSquareResearch.Edge01MordellWeilCoefficients
import MagicSquareResearch.Edge01MordellWeilDescent
import MagicSquareResearch.MixedMordellWeilGCDHeight

/-! A uniform translation height bound on the actual Edge01 class group. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section
open MagicSquareCenter.MixedMordellWeil (HeightControlled PolyHeightControlled logHeight_le_sum_scalar)
open MagicSquareCenter.MixedKummerAddition (commonFactor composed)

private def sumInputHeight (a : DivisorClass × DivisorClass) : ℝ :=
  kummerHeight a.1+kummerHeight a.2

private theorem sum_input_nonneg (a : DivisorClass × DivisorClass) : 0 ≤ sumInputHeight a :=
  add_nonneg (kummerHeight_nonneg a.1) (kummerHeight_nonneg a.2)

private theorem controlled_comp {A B : Type*} {h : A → ℝ} {j : B → ℝ} {f : A → ℚ[X]}
    (F : PolyHeightControlled h f) (w : B → A) (mono : ∀ b, h (w b) ≤ j b) :
    PolyHeightControlled j (f ∘ w) := by
  obtain ⟨⟨n,nd⟩,H⟩ := F
  refine ⟨⟨n,fun b => nd (w b)⟩,fun i => ?_⟩
  obtain ⟨L,C,hL,hH⟩ := H i
  exact ⟨L,C,hL,fun b => (hH (w b)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (mono b) hL) (le_refl _))⟩

private theorem normalize_controlled {A : Type*} {h : A → ℝ} {f : A → ℚ[X]}
    (nonneg : ∀ a, 0 ≤ h a) (F : PolyHeightControlled h f) :
    PolyHeightControlled h (fun a => normalize (f a)) := by
  classical
  have E (a : A) : normalize (f a)=f a*C (f a).leadingCoeff⁻¹ := by
    by_cases zero : f a=0
    · simp [zero]
    · rw [normalize_apply,coe_normUnit_of_ne_zero zero]
  simpa only [←E] using F.mul (PolyHeightControlled.C (F.leadingCoeff nonneg).inv)

private theorem coefficient_controls_sum_chart :
    PolyHeightControlled sumInputHeight (fun a => (reducedChart (a.1+a.2)).u) ∧
      PolyHeightControlled sumInputHeight (fun a => (reducedChart (a.1+a.2)).v) := by
  let A (a : DivisorClass × DivisorClass) := reducedChart a.1
  let B (a : DivisorClass × DivisorClass) := reducedChart a.2
  have l (a : DivisorClass × DivisorClass) : kummerHeight a.1 ≤ sumInputHeight a := by
    unfold sumInputHeight
    linarith [kummerHeight_nonneg a.2]
  have r (a : DivisorClass × DivisorClass) : kummerHeight a.2 ≤ sumInputHeight a := by
    unfold sumInputHeight
    linarith [kummerHeight_nonneg a.1]
  have Au : PolyHeightControlled sumInputHeight (fun a => (A a).u) :=
    controlled_comp abscissa_controlled Prod.fst l
  have Av : PolyHeightControlled sumInputHeight (fun a => (A a).v) :=
    controlled_comp ordinate_controlled Prod.fst l
  have Bu : PolyHeightControlled sumInputHeight (fun a => (B a).u) :=
    controlled_comp abscissa_controlled Prod.snd r
  have Bv : PolyHeightControlled sumInputHeight (fun a => (B a).v) :=
    controlled_comp ordinate_controlled Prod.snd r
  obtain ⟨g,e₁,f₁⟩ := PolyHeightControlled.extendedGCD sum_input_nonneg Au Bu
  obtain ⟨g',e₂,f₂⟩ := PolyHeightControlled.extendedGCD sum_input_nonneg g (Av.add Bv)
  have dn : PolyHeightControlled sumInputHeight (fun a =>
      commonFactor (A a).u (A a).v (B a).u (B a).v) := by
    simpa only [commonFactor_eq_normalize_raw, commonRaw] using
      normalize_controlled sum_input_nonneg g'
  have mu := PolyHeightControlled.C (g'.leadingCoeff sum_input_nonneg).inv
  have w : PolyHeightControlled sumInputHeight (fun a => sumOrdinate (A a) (B a)) := by
    unfold sumOrdinate
    have left := ((mu.mul e₂).mul e₁).mul (Au.divMod sum_input_nonneg dn).1 |>.mul Bv
    have right := ((mu.mul e₂).mul f₁).mul (Bu.divMod sum_input_nonneg dn).1 |>.mul Av
    have product := (PolyHeightControlled.const (h:=sumInputHeight) curve).add (Av.mul Bv)
    have last := (mu.mul f₂).mul (product.divMod sum_input_nonneg dn).1
    exact (left.add right).add last
  let c (a : DivisorClass × DivisorClass) := composedChart (A a) (B a)
  have cu : PolyHeightControlled sumInputHeight (fun a => (c a).u) := by
    simpa only [c,composedChart, reduceOrdinate,composed,pow_two] using
      ((Au.mul Bu).divMod sum_input_nonneg (dn.mul dn)).1
  have cv : PolyHeightControlled sumInputHeight (fun a => (c a).v) :=
    (w.divModByMonic sum_input_nonneg cu).2
  have sq := cv.mul cv
  have cq := ((PolyHeightControlled.const (h:=sumInputHeight) curve).sub sq).divMod
    sum_input_nonneg cu |>.1
  have cb := cq.mul (PolyHeightControlled.C (cq.leadingCoeff sum_input_nonneg).inv)
  have cr := (cv.neg.divModByMonic sum_input_nonneg cb).2
  have ueq (a : DivisorClass × DivisorClass) :
      (reducedChart (a.1+a.2)).u = if (c a).u.natDegree ≤ 2 then (c a).u else
        let q := (curve-(c a).v*(c a).v)/(c a).u
        q*C q.leadingCoeff⁻¹ := by
    rw [reduced_sum_formula]
    change (reducedOnce (c a)).u=_
    by_cases hs : (c a).u.natDegree ≤ 2
    · simp only [reducedOnce, if_pos hs]
    · simp only [reducedOnce, if_neg hs, complement_u, pow_two]
  have veq (a : DivisorClass × DivisorClass) :
      (reducedChart (a.1+a.2)).v = if (c a).u.natDegree ≤ 2 then (c a).v else
        let q := (curve-(c a).v*(c a).v)/(c a).u
        (-(c a).v)%ₘ (q*C q.leadingCoeff⁻¹) := by
    rw [reduced_sum_formula]
    change (reducedOnce (c a)).v=_
    by_cases hs : (c a).u.natDegree ≤ 2
    · simp only [reducedOnce, if_pos hs]
    · simp only [reducedOnce, if_neg hs, complement_v, complement_u, pow_two]
  constructor
  · simpa only [←ueq] using
      PolyHeightControlled.ite sum_input_nonneg (fun a => (c a).u.natDegree ≤ 2) cu cb
  · simpa only [←veq] using
      PolyHeightControlled.ite sum_input_nonneg (fun a => (c a).u.natDegree ≤ 2) cv cr

private theorem controlled_coordinates {A : Type*} {h : A → ℝ} (nonneg : ∀ a, 0 ≤ h a)
    (F : A → Chart) (U : PolyHeightControlled h (fun a => (F a).u))
    (V : PolyHeightControlled h (fun a => (F a).v)) (i : Fin 4) :
    HeightControlled h (fun a => coordinates (F a) i) := by
  let c (a : ℚ) : HeightControlled h (fun _ => a) := HeightControlled.const a
  let p (a : A) := (F a).u.coeff 0
  let s (a : A) := -(F a).u.coeff 1
  let b (a : A) := (F a).v.coeff 1
  have pH : HeightControlled h p := U.2 0
  have sH : HeightControlled h s := (U.2 1).neg
  have bH : HeightControlled h b := V.2 1
  have F₄ : HeightControlled h (fun a => fourth (s a) (p a) (b a)) := by
    unfold fourth
    exact ((((bH.pow 2).div (c 4620)).add ((c (9651/4620)).mul sH)).sub (sH.pow 3)).add (sH.mul pH)
  have T₂ : HeightControlled h (fun a => (![1,s a,p a,fourth (s a) (p a) (b a)] : Fin 4 → ℚ) i) := by
    fin_cases i
    · exact c 1
    · exact sH
    · exact pH
    · exact F₄
  have T₁ : HeightControlled h (fun a => (![0,1,-p a,(-p a)^2] : Fin 4 → ℚ) i) := by
    fin_cases i
    · exact c 0
    · exact c 1
    · exact pH.neg
    · exact pH.neg.pow 2
  have T₀ : HeightControlled h (fun _ => (![0,0,0,1] : Fin 4 → ℚ) i) :=
    c (![0,0,0,1] i)
  have eq (a : A) : coordinates (F a) i=
      if (F a).u.natDegree=2 then ![1,s a,p a,fourth (s a) (p a) (b a)] i
      else if (F a).u.natDegree=1 then ![0,1,-p a,(-p a)^2] i else ![0,0,0,1] i := by
    unfold coordinates
    split_ifs <;> rfl
  simpa only [←eq] using HeightControlled.ite nonneg (fun a => (F a).u.natDegree=2) T₂
    (HeightControlled.ite nonneg (fun a => (F a).u.natDegree=1) T₁ T₀)

theorem uniform_translation_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : DivisorClass, ∃ D : ℝ, ∀ x,
      kummerHeight (t+x) ≤ L*kummerHeight x+D := by
  classical
  let F (a : DivisorClass × DivisorClass) := reducedChart (a.1+a.2)
  obtain ⟨U,V⟩ := coefficient_controls_sum_chart
  have all i := controlled_coordinates sum_input_nonneg F U V i
  choose L D hL H using all
  refine ⟨∑ i, L i,Finset.sum_nonneg fun i _ => hL i,fun t =>
    ⟨(∑ i, L i)*kummerHeight t+(∑ i, D i),fun x => ?_⟩⟩
  rw [kummerHeight,kummer,Projectivization.logHeight_mk]
  apply (logHeight_le_sum_scalar _).trans
  refine (Finset.sum_le_sum (fun i _ => H i (t,x))).trans ?_
  simp only [sumInputHeight, Finset.sum_add_distrib, ←Finset.sum_mul]
  apply le_of_eq
  ring


/-- Once duplication expands this height, any finite evaluation image suffices for Mordell–Weil. -/
theorem fg_of_doubling_lower (image : (Set.range etaleEvaluation).Finite)
    {C : ℝ} (lower : ∀ x, 4*kummerHeight x-C≤kummerHeight (2 • x)) :
    AddGroup.FG DivisorClass := by
  let _ := northcott_kummerHeight
  obtain ⟨L,hL,hT⟩ := uniform_translation_bound
  exact fg_of_power_descent (doubles_finiteIndex_of_finite_image image) hL lower hT

theorem fg_of_radical_and_doubling
    (e : Set.range etaleEvaluation ↪ {x : SelmerCoordinates // inPairingRadical x})
    {C : ℝ} (lower : ∀ x, 4*kummerHeight x-C≤kummerHeight (2 • x)) :
    AddGroup.FG DivisorClass := by
  let _ : Finite (Set.range etaleEvaluation) := Finite.of_injective _ e.injective
  exact fg_of_doubling_lower (Set.toFinite _) lower

#print axioms uniform_translation_bound
#print axioms fg_of_radical_and_doubling
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
