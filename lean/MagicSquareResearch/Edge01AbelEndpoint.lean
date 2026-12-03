import MagicSquareResearch.Edge01AbelRank
import MagicSquareResearch.Edge01AbelAffine
import MagicSquareResearch.Edge01AbelLocal
import MagicSquareResearch.EdgeJ01FisherYanLocal

/-! The exact principal-function Abel identity sufficient for the physical edge. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Edge01SquareDisk EdgeOtherJacobians
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

theorem center_curve : (3:ℚ)^2=(curvePolynomial ℚ).eval 1 := by
  rw [eval_curvePolynomial]
  norm_num

def centerIdeal : IdealUnit := ordinaryIdeal center_curve (by norm_num)

def diskIdeal {x y : ℚ} (curve : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0) : IdealUnit :=
  ordinaryIdeal curve yn / centerIdeal

def period (F : Series) (q : K) : K := primitive (fun n => PowerSeries.coeff n F) q

private theorem period_zero (F : Series) : period F 0=0 := by
  have H := primitive_error (fun n => PowerSeries.coeff n F) (q:= (0:K)) (by simp)
  have E : ‖period F 0‖ ≤ 0 := by simpa [period] using H
  exact norm_eq_zero.mp (le_antisymm E (norm_nonneg _))

/-- The outstanding principal-divisor identity on the actual affine model.
L₀ and L₁ are the two anchor periods divided by 43. The source of a
principal function is the rank theorem on the actual ideal class group. -/
def PrincipalAbel43 (anchor : IdealUnit) (C : OrdinaryChart) (L₀ L₁ : O) : Prop :=
  ∀ x y : ℚ, ∀ h : y^2=(curvePolynomial ℚ).eval x, ∀ nz : y≠0,
  ∀ r s : O, (r:K)=(x:K) → (s:K)=(y:K) → reduce43 r=1 → reduce43 s=3 →
  ∀ (m k : ℤ) (f : FunctionFieldˣ),
    anchor^k * toPrincipalIdeal Affine FunctionField f=(diskIdeal h nz)^m →
    (m:K)*period C.A ((r-1:O):K)=(k:K)*43*(L₀:K) ∧
    (m:K)*period C.B ((r-1:O):K)=(k:K)*43*(L₁:K)

private theorem anchor_nontorsion (A : IdealUnit) (C : OrdinaryChart) {L₀ L₁ : O}
    (l₀ : reduce43 L₀=36) (abel : PrincipalAbel43 A C L₀ L₁) :
    ∀ k : ℤ, k≠0 → k • Additive.ofMul (ClassGroup.mk FunctionField A)≠0 := by
  intro k kn h
  have e : ClassGroup.mk FunctionField (A^k)=ClassGroup.mk FunctionField 1 := by
    apply Additive.ofMul.injective
    simpa only [map_zpow,ofMul_zpow,map_one,ofMul_one] using h
  obtain ⟨f,ef⟩ := ClassGroup.mk_eq_mk.mp e
  have hx : ((1:O):K)=((1:ℚ):K) := by norm_num
  have hy : ((3:O):K)=((3:ℚ):K) := by
    change PadicInt.Coe.ringHom (3:O)=(Rat.castHom K) (3:ℚ)
    rw [map_ofNat,map_ofNat]
  have h₃ : reduce43 (3:O)=3 := map_ofNat _ _
  have law := (abel 1 3 center_curve (by norm_num) 1 3 hx hy (map_one _) h₃
    1 k f (by simpa [diskIdeal,centerIdeal] using ef)).1
  have E : (k:K)*43*(L₀:K)=0 := by
    simpa only [sub_self,PadicInt.coe_zero,period_zero,Int.cast_one,one_mul] using law.symm
  have nz : (L₀:K)≠0 := (unit_of_residue (by rw [l₀]; decide)).map PadicInt.Coe.ringHom |>.ne_zero
  exact (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr kn) (by norm_num)) nz) E

/-- The missing global inputs are the rank bound on this class group and
the identity for its actual principal functions. All moving-point and
integer-multiple data are constructed from the supplied rational point. -/
theorem disk_periods_of_principal_abel (rank : Module.rank ℤ DivisorClass ≤ 1)
    (A : IdealUnit) (C : OrdinaryChart) (L₀ L₁ : O)
    (l₀ : reduce43 L₀=36) (l₁ : reduce43 L₁=14)
    (abel : PrincipalAbel43 A C L₀ L₁) : DiskPeriods43 := by
  intro n d y hd hx hy
  obtain ⟨w,r,s,_,wn,wcurve,hr,hs,_,rr,rs,q⟩ := point_positive_sheet hd hx hy
  let x : ℚ := ((n:ℚ)/(d:ℚ))^2
  have re : (r:K)=(x:K) := by simpa [x] using hr
  obtain ⟨m,k,f,hm,rel⟩ := principal_multiple_of_rank_le_one Affine rank A
    (diskIdeal wcurve wn) (anchor_nontorsion A C l₀ abel)
  obtain ⟨e₀,e₁⟩ := abel x w wcurve wn r s re hs rr rs m k f rel
  refine ⟨fun n => PowerSeries.coeff n C.A,fun n => PowerSeries.coeff n C.B,L₀,L₁,m,k*43,
    ?_,?_,l₀,l₁,hm,?_,?_⟩
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using C.common_const
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using C.unit_const
  · rw [q] at e₀
    simpa only [period,Int.cast_mul,Int.cast_ofNat] using e₀
  · rw [q] at e₁
    simpa only [period,Int.cast_mul,Int.cast_ofNat] using e₁

theorem edge_collision_of_principal_abel {r s : ℕ} (dim : r + 2 + s = 5)
    (hRank : 1 ≤ r) (hSha : 2 ≤ s)
    (rank_identification : Module.rank ℤ DivisorClass ≤ (r : Cardinal))
    (A : IdealUnit) (C : OrdinaryChart) (L₀ L₁ : O)
    (l₀ : reduce43 L₀=36) (l₁ : reduce43 L₁=14)
    (abel : PrincipalAbel43 A C L₀ L₁)
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 := by
  apply EdgeJ01FisherYan.full_edge_from_classical_inputs dim hRank hSha _ hl hu hs
  intro r1
  apply disk_of_periods
  apply disk_periods_of_principal_abel _ A C L₀ L₁ l₀ l₁ abel
  simpa only [r1,Nat.cast_one] using rank_identification

#print axioms disk_periods_of_principal_abel
#print axioms edge_collision_of_principal_abel

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

