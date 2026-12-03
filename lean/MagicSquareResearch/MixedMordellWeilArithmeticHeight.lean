import MagicSquareResearch.MixedMordellWeil

/-! Elementary height estimates for arithmetic on the rational chart coordinates. -/
namespace MagicSquareCenter.MixedMordellWeil

open MixedCantorGeometry
noncomputable section

/-- A function has a linear height bound in the input height. -/
def HeightControlled {A : Type*} (h : A → ℝ) (f : A → ℚ) : Prop :=
  ∃ L C : ℝ, 0≤L ∧ ∀ x, Height.logHeight₁ (f x)≤L*h x+C

namespace HeightControlled

variable {A : Type*} {h : A → ℝ} {f g : A → ℚ}

theorem const (a : ℚ) : HeightControlled h (fun _ => a) :=
  ⟨0,Height.logHeight₁ a,le_rfl,fun _ => by simp⟩

theorem of_le (L C : ℝ) (hL : 0≤L)
    (H : ∀ x, Height.logHeight₁ (f x)≤L*h x+C) : HeightControlled h f :=
  ⟨L,C,hL,H⟩

theorem add (F : HeightControlled h f) (G : HeightControlled h g) :
    HeightControlled h (fun x => f x+g x) := by
  obtain ⟨L,C,hL,hF⟩ := F
  obtain ⟨M,D,hM,hG⟩ := G
  refine ⟨L+M,C+D+Height.totalWeight ℚ*Real.log 2,add_nonneg hL hM,fun x => ?_⟩
  nlinarith only [Height.logHeight₁_add_le (f x) (g x),hF x,hG x]

theorem neg (F : HeightControlled h f) : HeightControlled h (fun x => -f x) := by
  obtain ⟨L,C,hL,hF⟩ := F
  exact ⟨L,C,hL,by simpa using hF⟩

theorem sub (F : HeightControlled h f) (G : HeightControlled h g) :
    HeightControlled h (fun x => f x-g x) := by simpa only [sub_eq_add_neg] using F.add G.neg

theorem mul (F : HeightControlled h f) (G : HeightControlled h g) :
    HeightControlled h (fun x => f x*g x) := by
  obtain ⟨L,C,hL,hF⟩ := F
  obtain ⟨M,D,hM,hG⟩ := G
  refine ⟨L+M,C+D,add_nonneg hL hM,fun x => ?_⟩
  nlinarith only [Height.logHeight₁_mul_le (f x) (g x),hF x,hG x]

theorem inv (F : HeightControlled h f) : HeightControlled h (fun x => (f x)⁻¹) := by
  obtain ⟨L,C,hL,hF⟩ := F
  exact ⟨L,C,hL,by simpa only [Height.logHeight₁_inv] using hF⟩

theorem div (F : HeightControlled h f) (G : HeightControlled h g) :
    HeightControlled h (fun x => f x/g x) := by simpa only [div_eq_mul_inv] using F.mul G.inv

theorem pow (F : HeightControlled h f) (n : ℕ) :
    HeightControlled h (fun x => f x^n) := by
  obtain ⟨L,C,hL,hF⟩ := F
  refine ⟨n*L,n*C,mul_nonneg (Nat.cast_nonneg _) hL,fun x => ?_⟩
  simpa only [Height.logHeight₁_pow,mul_add,mul_assoc] using
    mul_le_mul_of_nonneg_left (hF x) (Nat.cast_nonneg n : (0:ℝ)≤n)

theorem of_sq (F : HeightControlled h (fun x => f x^2)) : HeightControlled h f := by
  obtain ⟨L,C,hL,hF⟩ := F
  refine ⟨L/2,C/2,by positivity,fun x => ?_⟩
  have E := hF x
  rw [Height.logHeight₁_pow] at E
  norm_num at E
  linarith

theorem ite (nonneg : ∀ x, 0≤h x) (p : A → Prop) [DecidablePred p]
    (F : HeightControlled h f) (G : HeightControlled h g) :
    HeightControlled h (fun x => if p x then f x else g x) := by
  obtain ⟨L,C,hL,hF⟩ := F
  obtain ⟨M,D,_,hG⟩ := G
  refine ⟨max L M,max C D,hL.trans (le_max_left _ _),fun x => ?_⟩
  change Height.logHeight₁ (if p x then f x else g x)≤_
  by_cases hp : p x
  · rw [if_pos hp]
    exact (hF x).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg x))
      (le_max_left _ _))
  · rw [if_neg hp]
    exact (hG x).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (nonneg x))
      (le_max_right _ _))

theorem sum {I : Type*} (s : Finset I) (f : I → A → ℚ)
    (F : ∀ i∈s, HeightControlled h (f i)) : HeightControlled h (fun x => ∑ i∈s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (h:=h) 0)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (F i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => F j (Finset.mem_insert_of_mem hj)))

end HeightControlled

/-- Tuple height is bounded by the sum of the heights of its scalar entries. -/
theorem logHeight_le_sum_scalar {I : Type*} [Fintype I] (v : I → ℚ) :
    Height.logHeight v≤∑ i, Height.logHeight₁ (v i) := by
  classical
  let row (i j : I) := if i=j then v i else 1
  have rowBound (i : I) : Height.logHeight (row i)≤Height.logHeight₁ (v i) := by
    let f (j : I) : Fin 2 := if i=j then 0 else 1
    have e : row i= (![v i,1] : Fin 2 → ℚ) ∘ f := by
      funext j
      by_cases hj : i=j <;> simp [row,f,hj]
    rw [e,Height.logHeight₁_eq_logHeight]
    exact Height.logHeight_comp_le _ _
  have productBound (s : Finset I) :
      Height.logHeight (∏ i∈s, row i)≤∑ i∈s, Height.logHeight₁ (v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact (Height.logHeight_mul_le _ _).trans (add_le_add (rowBound i) ih)
  have e : (∏ i, row i)=v := by
    funext j
    rw [Finset.prod_apply]
    simp only [row,Finset.prod_ite_eq',Finset.mem_univ,if_true]
  simpa only [e] using productBound Finset.univ

#print axioms HeightControlled.sum
#print axioms logHeight_le_sum_scalar

end
end MagicSquareCenter.MixedMordellWeil

