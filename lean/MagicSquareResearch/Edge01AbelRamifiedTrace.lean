import MagicSquareResearch.Edge01AbelReciprocity

/-! The two sheets at the branch are encoded by parity of the actual annular expansions. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial Edge01SquareDisk
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "T" => (PowerSeries.X : O⟦X⟧)

variable {r : Radius}

def annRes : Series r →+ K where
  toFun W := W.coeff (-1)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem annRes_apply (W : Series r) : annRes W=W.coeff (-1) := rfl

@[simp] theorem annRes_D (W : Series r) : annRes (D W)=0 := by
  simp [D_coeff]

def flip : Series r →+* Series r where
  toFun W :=
    ⟨fun i => (-1:K)^i*W.coeff i, W.good.congr (by
      intro i
      change ‖W.coeff i‖*r.val^i=‖(-1:K)^i*W.coeff i‖*r.val^i
      simp [norm_mul,norm_zpow])⟩
  map_zero' := ext fun i => by simp
  map_one' := ext fun i => by
    change (-1:K)^i*(1:Series r).coeff i=(1:Series r).coeff i
    by_cases h : i=0 <;> simp [h]
  map_add' x y := ext fun i => by
    change (-1:K)^i*(x.coeff i+y.coeff i)=_
    exact mul_add ..
  map_mul' x y := ext fun k => by
    change (-1:K)^k*convolution x.coeff y.coeff k =
      ∑' i : ℤ, ((-1:K)^i*x.coeff i)*((-1:K)^(k-i)*y.coeff (k-i))
    rw [convolution,←tsum_mul_left]
    apply tsum_congr; intro i
    rw [show (-1:K)^k=(-1:K)^i*(-1:K)^(k-i) by
      rw [←zpow_add₀ (by norm_num : (-1:K)≠0),add_sub_cancel]]
    ring

@[simp] theorem flip_coeff (W : Series r) (i : ℤ) :
    (flip W).coeff i=(-1:K)^i*W.coeff i := rfl

theorem flip_integral (rs : r.val<1) (g : O⟦X⟧) :
    flip (integral rs g)=integral rs (PowerSeries.rescale (-1:O) g) := by
  ext i
  simp only [flip_coeff,integral_coeff]
  by_cases h : 0 ≤ i
  · lift i to ℕ using h
    simp only [up_nat,zpow_natCast,PowerSeries.coeff_map,PowerSeries.coeff_rescale,map_mul,map_pow,map_neg,map_one]
  · simp [up_neg _ (lt_of_not_ge h)]

theorem annRes_of_fixed {W : Series r} (h : flip W=W) : annRes W=0 := by
  have E := congrArg (fun V : Series r => V.coeff (-1)) h
  change (-1:K)^(-1:ℤ)*W.coeff (-1)=W.coeff (-1) at E
  norm_num at E
  change W.coeff (-1)=0
  linear_combination -E/2

private def flipIntegral : O⟦X⟧ →ₐ[O] O⟦X⟧ where
  toRingHom := PowerSeries.rescale (-1)
  commutes' a := by
    change PowerSeries.rescale (-1:O) (PowerSeries.C a)=PowerSeries.C a
    ext n
    by_cases h : n=0 <;> simp [PowerSeries.coeff_C,h]

private theorem flip_integral_X : flipIntegral T=-T := PowerSeries.rescale_neg_one_X

private theorem flip_integral_constant (x : O⟦X⟧) :
    (flipIntegral x).constantCoeff=x.constantCoeff := by
  change (PowerSeries.rescale (-1:O) x).constantCoeff=_
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,←PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale,pow_zero,one_mul]

private theorem branch_degree_one_unit (W : BranchChart) :
    IsUnit ((curvePolynomial O:O⟦X⟧).coeff 1) := by
  have E := congrArg PowerSeries.constantCoeff W.first_form
  rw [map_mul,map_one] at E
  have D : (aeval W.x (curvePolynomial O).derivative : O⟦X⟧).constantCoeff=
      (curvePolynomial O).coeff 1 := by
    let c : O⟦X⟧ →ₐ[O] O := { PowerSeries.constantCoeff with
      commutes' := fun a => PowerSeries.constantCoeff_C a }
    have H := (Polynomial.aeval_algHom_apply c W.x (curvePolynomial O).derivative).symm
    change PowerSeries.constantCoeff (aeval W.x (curvePolynomial O).derivative) =
      (curvePolynomial O).derivative.eval W.x.constantCoeff at H
    rw [H,W.center,←coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [D] at E
  rw [Polynomial.coeff_coe]
  exact IsUnit.of_mul_eq_one _ (by rwa [mul_comm])

private theorem branch_parameter_unique (W : BranchChart) {x : O⟦X⟧}
    (h₀ : x.constantCoeff=0) (h : aeval x (curvePolynomial O)=T^2) : x=W.x := by
  let G : O⟦X⟧ := curvePolynomial O
  let g₁ := branch_degree_one_unit W
  let H := G.substInvOfIsUnit g₁
  have G₀ : G.constantCoeff=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (curvePolynomial O:O⟦X⟧)=0
    rw [Polynomial.coeff_coe,coeff_zero_eq_eval_zero,eval_curvePolynomial]
    simp
  have recover (v : O⟦X⟧) (v₀ : v.constantCoeff=0) (hv : aeval v (curvePolynomial O)=T^2) :
      H.subst (T^2)=v := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero v₀
    rw [←PowerSeries.subst_coe hs] at hv
    change G.subst v=T^2 at hv
    rw [←hv,←PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero G₀) hs,
      G.subst_substInvOfIsUnit_left G₀ g₁,PowerSeries.subst_X hs]
  exact (recover x h₀ h).symm.trans (recover W.x W.center W.equation)

theorem branch_x_fixed (rs : r.val<1) (W : BranchChart) : flip (integral rs W.x)=integral rs W.x := by
  rw [flip_integral]
  change integral rs (flipIntegral W.x)=_
  apply congrArg (integral rs)
  apply branch_parameter_unique W
  · rw [flip_integral_constant,W.center]
  · rw [Polynomial.aeval_algHom_apply,W.equation,map_pow,flip_integral_X,neg_sq]

theorem branch_first_fixed (rs : r.val<1) (W : BranchChart) :
    flip (integral rs W.A)=integral rs W.A := by
  rw [flip_integral]
  change integral rs (flipIntegral W.A)=_
  have X : flipIntegral W.x=W.x := by
    apply branch_parameter_unique W
    · rw [flip_integral_constant,W.center]
    · rw [Polynomial.aeval_algHom_apply,W.equation,map_pow,flip_integral_X,neg_sq]
  have E := congrArg flipIntegral W.first_form
  rw [map_mul,←Polynomial.aeval_algHom_apply,X,map_one] at E
  have H := W.first_form
  exact congrArg (integral rs) (calc
    flipIntegral W.A = (flipIntegral W.A)*(aeval W.x (curvePolynomial O).derivative*W.A) := by rw [mul_comm _ W.A,H,mul_one]
    _ = W.A := by rw [←mul_assoc,E,one_mul])

theorem branch_second_fixed (rs : r.val<1) (W : BranchChart) :
    flip (integral rs W.B)=integral rs W.B := by
  rw [W.second_form,map_mul,map_mul,branch_x_fixed rs W,branch_first_fixed rs W]

theorem branch_derivative (rs : r.val<1) (W : BranchChart) :
    D (integral rs W.x)=2*(mono 1 1)*integral rs W.A := by
  have E := congrArg (PowerSeries.derivative O) W.equation
  rw [Derivation.map_aeval,Derivation.leibniz_pow] at E
  simp only [smul_eq_mul,PowerSeries.derivative_X,show 2-1=1 by decide,pow_one,mul_one,two_nsmul] at E
  have H : (PowerSeries.derivative O) W.x=2*T*W.A := by
    linear_combination W.A*E - ((PowerSeries.derivative O) W.x)*W.first_form
  have D := D_disk_integral rs W.x
  rw [disk_series,disk_series,H] at D
  have X : integral rs T=mono 1 1 := (disk_series rs T).symm.trans (disk_X rs)
  simpa only [map_mul,map_ofNat,X] using D

/-- On the ramified disk the even part of the trace contributes zero.
The odd part contributes one half of the differential pulled back from X. -/
theorem branch_trace_residue (rs : r.val<1) (W : BranchChart) {a b : Series r}
    (ha : flip a=a) :
    annRes (integral rs W.A*(a+mono 1 1*b))=
      annRes (b*D (integral rs W.x))/2 := by
  have Z : annRes (integral rs W.A*a)=0 :=
    annRes_of_fixed (by rw [map_mul,branch_first_fixed,ha])
  rw [mul_add,map_add,Z,zero_add,branch_derivative]
  have E : b*(2*mono 1 1*integral rs W.A)=
      (integral rs W.A*(mono 1 1*b))+(integral rs W.A*(mono 1 1*b)) := by ring
  rw [E,map_add]
  ring

#print axioms branch_x_fixed
#print axioms branch_derivative
#print axioms branch_trace_residue

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
