import MagicSquareResearch.MixedAbelAnnulusProductPowerSeries

/-! The prepared quotient is the product of its numerator and the reciprocal polynomial. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open MixedAbelBoundary
open MixedAbelDiskDivisor (Disk includeSeries)
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]
local notation "O" => ℤ_[7]
variable {r : Radius}

theorem disk_integral (rs : r.val<1) (g : O⟦X⟧) (i : ℤ) :
    (disk rs (includeSeries g)).coeff i=up (g.map PadicInt.Coe.ringHom) i := by
  rw [disk_coeff,MixedAbelPolar.regularSeries_apply]

theorem reverse_coeff (P : Polynomial O) (k : ℤ) :
    up ((P:O⟦X⟧).map PadicInt.Coe.ringHom) (k+P.natDegree)=down (P.reverse:O⟦X⟧) k := by
  let d := P.natDegree
  by_cases a : k + d < 0
  · rw [up_neg _ a]
    have b : P.reverse.natDegree<(-k).toNat := P.reverse_natDegree_le.trans_lt (by dsimp [d] at a; omega)
    simp [down,up,show 0≤ -k by dsimp [d] at a; omega,PowerSeries.coeff_map,Polynomial.coeff_eq_zero_of_natDegree_lt b]
  · by_cases s : k≤0
    · have h : (-k).toNat≤P.natDegree := by dsimp [d] at a; omega
      simp only [down,up,if_pos (show 0≤k+P.natDegree by omega),if_pos (show 0≤ -k by omega),
        PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_reverse,Polynomial.revAt_le h]
      rw [show (k+P.natDegree).toNat=P.natDegree-(-k).toNat by omega]
    · have b : P.natDegree<(k+P.natDegree).toNat := by omega
      simp [down,up,s,show ¬0≤ -k by omega,show 0≤k+P.natDegree by omega,PowerSeries.coeff_map,Polynomial.coeff_eq_zero_of_natDegree_lt b]

def inverseSeries (d : ℕ) (v : O⟦X⟧) {ρ : ℝ} (rp : 0≤ρ) (hr : ρ<r.val)
    (decay : ∀ n, ‖v.coeff n‖≤ρ^n) : Series r :=
  mono (-(d:ℤ)) 1 * negative v rp hr decay

theorem prepared_inverse_mul (rs : r.val<1) (P : Polynomial O) (v : O⟦X⟧)
    (inv : (P.reverse:O⟦X⟧)*v=1) {ρ : ℝ} (rp : 0≤ρ) (hr : ρ<r.val)
    (decay : ∀ n, ‖v.coeff n‖≤ρ^n) :
    disk rs (includeSeries (P:O⟦X⟧))*inverseSeries P.natDegree v rp hr decay=1 := by
  rw [inverseSeries,←mul_assoc,mul_comm (disk rs _) (mono _ _)]
  ext k
  rw [mul_coeff]
  have E : (mono (-(P.natDegree:ℤ)) (1:K)*disk rs (includeSeries (P:O⟦X⟧))).coeff=down (P.reverse:O⟦X⟧) := by
    funext j
    rw [mono_mul,one_mul,sub_neg_eq_add,disk_integral,reverse_coeff]
  rw [E]
  change convolution (fun i => up _ (-i)) (fun i => up _ (-i)) k=_
  rw [reflect_mul,←up_mul,←map_mul,inv,map_one]
  by_cases h : k=0
  · subst k; simp [up,PowerSeries.coeff_one]
  · by_cases p : 0≤ -k
    · have n : (-k).toNat≠0 := by omega
      simp [up,p,PowerSeries.coeff_one,n,h]
    · simp [up,p,h] <;> omega

theorem prepared_coeff (rs : r.val<1) (d : ℕ) (f v : O⟦X⟧) {ρ : ℝ}
    (rp : 0≤ρ) (hr : ρ<r.val) (decay : ∀ n, ‖v.coeff n‖≤ρ^n) (k : ℤ) :
    (disk rs (includeSeries f)*inverseSeries d v rp hr decay).coeff k =
    MixedAbelPrepared.quotientCoeff d f v k := by
  rw [inverseSeries,mul_left_comm,mono_mul,one_mul,sub_neg_eq_add,mul_coeff]
  let s := k+(d:ℤ)
  let t (i : ℤ) := up (f.map PadicInt.Coe.ringHom) i * down v (s-i)
  let j (n : ℕ) : ℤ := n+(s.toNat:ℤ)
  have J : Function.Injective j := by intro m n e; dsimp [j] at e; omega
  have sup : Function.support t ⊆ Set.range j := by
    intro i hi
    have H : 0 ≤ i ∧ s ≤ i := by
      by_contra! h
      by_cases a : 0 ≤ i
      · exact hi (by change up _ i * up _ (-(s-i))=0; rw [up_neg _ (show -(s-i)<0 by have := h a; omega),mul_zero])
      · exact hi (by simp [t,up_neg _ (show i<0 by omega)])
    exact ⟨(i-s.toNat).toNat,by dsimp [j]; omega⟩
  have S : (disk rs (includeSeries f)).coeff=up (f.map PadicInt.Coe.ringHom) := funext (disk_integral rs f)
  rw [S]
  change (∑' i,t i)=_
  rw [←J.tsum_eq sup]
  unfold MixedAbelPrepared.quotientCoeff
  apply tsum_congr; intro n
  have pos : 0≤j n := by dsimp [j]; omega
  have neg : 0≤ -(s-j n) := by dsimp [j]; omega
  simp only [t,down,up,if_pos pos,if_pos neg,PowerSeries.coeff_map,
    show (j n).toNat=n+s.toNat by dsimp [j]; omega,
    show (-(s-j n)).toNat=n+(-s).toNat by dsimp [j]; omega]
  rfl

#print axioms prepared_inverse_mul
#print axioms prepared_coeff
end
end MagicSquareCenter.MixedAbelAnnulusProduct
