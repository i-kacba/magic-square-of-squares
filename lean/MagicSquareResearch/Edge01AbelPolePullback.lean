import MagicSquareResearch.Edge01AbelRamifiedTrace

/-! Residue of a pulled-back pole in the ordinary and ramified coordinates. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial Edge01SquareDisk
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "T" => (PowerSeries.X : O⟦X⟧)
variable {r : Radius}

theorem scalar_annRes (c : K) (U : Series r) :
    annRes (scalar c*U)=c*annRes U := by
  change (mono 0 c*U).coeff (-1)=c*U.coeff (-1)
  rw [mono_mul,sub_zero]

theorem D_scalar (c : K) : D (scalar c : Series r)=0 := by
  ext i
  simp only [D_coeff,zero_coeff]
  change ((i+1:ℤ):K)*(if i+1=0 then c else 0)=0
  split_ifs with h
  · simp [h]
  · simp

theorem annRes_integral (rs : r.val<1) (U : O⟦X⟧) :
    annRes (integral rs U)=0 := by
  rw [annRes_apply,integral_coeff,up_neg _ (by norm_num)]

theorem D_integral (rs : r.val<1) (U : O⟦X⟧) :
    D (integral rs U)=integral rs (PowerSeries.derivative O U) := by
  simpa only [disk_series] using D_disk_integral rs U

def logRes (u : (Series r)ˣ) : K := annRes ((↑u⁻¹:Series r)*D (u:Series r))

theorem logRes_mul (u v : (Series r)ˣ) : logRes (u*v)=logRes u+logRes v := by
  unfold logRes
  simp only [mul_inv_rev,Units.val_mul,D.leibniz,smul_eq_mul,←map_add]
  congr 1
  calc
    _ = ((↑v⁻¹:Series r)*v)*((↑u⁻¹:Series r)*D (u:Series r))+
        ((↑u⁻¹:Series r)*u)*((↑v⁻¹:Series r)*D (v:Series r)) := by ring
    _ = _ := by rw [Units.inv_mul,Units.inv_mul,one_mul,one_mul]

theorem logRes_scalar (c : Kˣ) : logRes (Units.map (scalar (r:=r)).toMonoidHom c)=0 := by
  change annRes (_*D (scalar (r:=r) (c:K)))=0
  rw [D_scalar,mul_zero,map_zero]

theorem logRes_integral (rs : r.val<1) (u : (O⟦X⟧)ˣ) :
    logRes (Units.map (integral rs).toMonoidHom u)=0 := by
  simp only [logRes,←map_inv,Units.coe_map,RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe]
  rw [D_integral,←map_mul,annRes_integral]

def linearUnit (rs : r.val<1) (q : O) (small : ‖(q:K)‖<r.val) : (Series r)ˣ :=
  let E : integral rs (T-PowerSeries.C q)*pole (q:K) small=1 := by
    simpa only [diskFactor43,disk_series] using pole_mul (rs:=rs) q small
  ⟨integral rs (T-PowerSeries.C q),pole (q:K) small,E,by rwa [mul_comm]⟩

theorem logRes_linear (rs : r.val<1) (q : O) (small : ‖(q:K)‖<r.val) :
    logRes (linearUnit rs q small)=1 := by
  change annRes (pole (q:K) small*D (integral rs (T-PowerSeries.C q)))=1
  rw [D_integral,map_sub,PowerSeries.derivative_X,PowerSeries.derivative_C,sub_zero,map_one,mul_one]
  change (q:K)^0=1
  simp

/-- All higher pole terms are exact differentials under pullback. -/
theorem annRes_inverse_pow (u : (Series r)ˣ) (n : ℕ) :
    annRes ((↑u⁻¹:Series r)^(n+1)*D (u:Series r))=if n=0 then logRes u else 0 := by
  cases n with
  | zero => simp [logRes]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero _)]
    let v : Series r := ↑u⁻¹
    have I : v*(u:Series r)=1 := Units.inv_mul u
    have E := congrArg (D (r:=r)) I
    simp only [D.leibniz,smul_eq_mul,D.map_one_eq_zero] at E
    have H : D v= -v^2*D (u:Series r) := by
      linear_combination v*E - D v*I
    have J := annRes_D (v^(n+1))
    rw [D.leibniz_pow,show n+1-1=n by omega,H] at J
    have e : v^n*(-v^2*D (u:Series r))= -(v^(n+1+1)*D (u:Series r)) := by
      calc
        _ = -(v^n*v^2*D (u:Series r)) := by ring
        _ = _ := by rw [←pow_add,show n+2=n+1+1 by omega]
    simp only [smul_eq_mul] at J
    rw [e,map_nsmul,map_neg,nsmul_eq_mul] at J
    exact neg_eq_zero.mp ((mul_eq_zero.mp J).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

/-- The polynomial part of a trace also pulls back to an exact differential. -/
theorem annRes_polynomial (x : Series r) (p : K[X]) :
    annRes (p.eval₂ scalar x*D x)=0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add,add_mul,map_add,hp,hq,add_zero]
  | monomial n a =>
    rw [eval₂_monomial,mul_assoc,scalar_annRes]
    have H := annRes_D (x^(n+1))
    rw [D.leibniz_pow,show n+1-1=n by omega,map_nsmul,nsmul_eq_mul] at H
    simp only [smul_eq_mul] at H
    rw [(mul_eq_zero.mp H).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),mul_zero]

/-- At the branch the two inverse factors may coincide. Their residues
still add with multiplicity two, including at the point with ordinate zero. -/
theorem branch_abscissa_unit (rs : r.val<1) (W : BranchChart) {z w : O}
    (cw : w^2=(curvePolynomial O).eval z) (rz : reduce43 z=0)
    (small : ‖(w:K)‖<r.val) :
    ∃ u : (Series r)ˣ, (u:Series r)=integral rs (W.x-PowerSeries.C z) ∧ logRes u=2 := by
  obtain ⟨V,hV⟩ := W.abscissa_factors cw rz
  have hn : ‖((-w:O):K)‖<r.val := by simpa only [PadicInt.coe_neg,norm_neg] using small
  refine ⟨Units.map (integral rs).toMonoidHom V* (linearUnit rs w small*linearUnit rs (-w) hn),?_,?_⟩
  · simp only [Units.val_mul,Units.coe_map]
    rw [hV,map_mul,map_mul]
    rfl
  · rw [logRes_mul,logRes_mul,logRes_integral,logRes_linear,logRes_linear]
    norm_num

#print axioms annRes_inverse_pow
#print axioms annRes_polynomial
#print axioms branch_abscissa_unit

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
