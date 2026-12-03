import MagicSquareResearch.MixedAbelInactiveCenters
import MagicSquareResearch.MixedAbelInactiveCentersDegree
import Mathlib.Algebra.Polynomial.Reverse

/-! Regularity of the trace coefficient at the inactive infinity center. -/
namespace MagicSquareCenter.MixedAbelInactiveCenters

open Polynomial MixedAbelGlobalResidue MixedAbelTraceSupport MixedAbelRelation MixedCantorLog
open MixedAbelSpecialization (modelPolynomial modelPolynomial_degree)
open MixedCantorGeometry (Affine base curve_degree)
open scoped LaurentSeries PowerSeries
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
local notation "L" => K⸨X⸩
local notation "S" => PowerSeries K

private theorem pole_degree_bounds (w : Affine) :
    2*w.re.natDegree≤w.norm.natDegree ∧
      (w.im≠0 → 2*w.im.natDegree+5≤w.norm.natDegree) := by
  have E : w.norm=w.re^2-curve*w.im^2 := by
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero]
    ring
  have r : (w.re^2).natDegree=2*w.re.natDegree := natDegree_pow _ _
  by_cases Z : w.im=0
  · rw [E,Z,zero_pow (by decide : 2≠0),mul_zero,sub_zero,r]
    exact ⟨le_rfl,fun H => (H rfl).elim⟩
  have gn : curve≠0 := by
    intro V
    have E := curve_degree
    simp [V] at E
  have i : (curve*w.im^2).natDegree=5+2*w.im.natDegree := by
    rw [natDegree_mul gn (pow_ne_zero _ Z),curve_degree,natDegree_pow]
  rcases lt_trichotomy (w.re^2).natDegree (curve*w.im^2).natDegree with H|H|H
  · rw [E,natDegree_sub_eq_right_of_natDegree_lt H,i]
    rw [r,i] at H
    constructor <;> omega
  · rw [r,i] at H
    omega
  · rw [E,natDegree_sub_eq_left_of_natDegree_lt H,r]
    rw [r,i] at H
    constructor <;> omega

omit [CharZero K] in
private theorem ps_polynomial (p : K[X]) : ps (p:S)=aeval (T:L) p := by
  let i : K[X] →ₐ[K] S := Polynomial.coeToPowerSeries.algHom K
  have I (q : K[X]) : i q=(q:S) := by
    change PowerSeries.map (algebraMap K K) (q:S)=_
    simp only [Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
  have E : psAlg.comp i=aeval (T:L) := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    change ps (i X)=T
    rw [I,Polynomial.coe_X]
    exact HahnSeries.ofPowerSeries_X
  exact (congrArg (HahnSeries.ofPowerSeries ℤ K) (I p)).symm.trans (DFunLike.congr_fun E p)

private theorem T_nonzero : (T:L)≠0 := by simp

/-- Polynomial reflection is valid at infinity with a prescribed width. -/
private theorem reflect_at_infinity (p : K[X]) (n : ℕ) (h : p.natDegree≤n) :
    ps (p.reflect n:S)=infinity (pRat p)*(T:L)^n := by
  let : Invertible ((T:L)⁻¹) := invertibleOfNonzero (inv_ne_zero T_nonzero)
  have E := eval₂_reflect_mul_pow (algebraMap K L) (T:L)⁻¹ n p h
  rw [invOf_eq_inv,inv_inv,inv_pow,←aeval_def,←aeval_def,←div_eq_mul_inv] at E
  rw [ps_polynomial,infinity_poly]
  exact (div_eq_iff (pow_ne_zero _ T_nonzero)).mp E

/-- A degree gap of k gives a factor `T^k` in the regular expansion at infinity. -/
private theorem fraction_at_infinity (p q : K[X]) (qn : q≠0) (k : ℕ)
    (bound : p≠0 → p.natDegree+k≤q.natDegree) :
    ∃ B : S, infinity (pRat p/pRat q)=(T:L)^k*ps B := by
  by_cases Z : p=0
  · exact ⟨0,by simp [Z]⟩
  let n := q.natDegree
  let m := n-k
  let P : S := (p.reflect m : K[X])
  let Q : S := (q.reflect n : K[X])
  have H := bound Z
  have hp : p.natDegree ≤ m := by dsimp [m,n]; omega
  have nk : m+k=n := by dsimp [m,n]; omega
  have rp : ps P=infinity (pRat p)*(T:L)^m := reflect_at_infinity p m hp
  have rq : ps Q=infinity (pRat q)*(T:L)^n := reflect_at_infinity q n le_rfl
  have Qn : Q.constantCoeff≠0 := by
    change ((q.reflect n:S)).constantCoeff≠0
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,coeff_reflect,
      revAt_le (Nat.zero_le _),Nat.sub_zero]
    change q.coeff q.natDegree≠0
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr qn
  obtain ⟨I,inv⟩ := ps_inverse Q Qn
  have d : infinity (pRat q)≠0 := (_root_.map_ne_zero infinity).2 (RatFunc.algebraMap_ne_zero qn)
  have power : (T:L)^n=(T:L)^m*(T:L)^k := by rw [←pow_add,nk]
  refine ⟨P*I,?_⟩
  rw [map_div₀]
  calc
    _ = (ps P/ps Q)*(T:L)^k := by
      rw [rp,rq,power]
      field_simp [d,T_nonzero]
    _ = _ := by rw [div_eq_mul_inv,inv,ps_mul]; ring

private abbrev infinityG : S :=
  PowerSeries.X*((modelPolynomial K).reflect 5:S)

private theorem infinity_eq : infinity (pRat (modelPolynomial K))*((T:L)^3)^2 =
    ps (infinityG (K:=K)) := by
  rw [show (infinityG (K:=K))=PowerSeries.X*((modelPolynomial K).reflect 5:S) from rfl,
    ps_mul,show ps (PowerSeries.X:S)=(T:L) from HahnSeries.ofPowerSeries_X,reflect_at_infinity _ 5 (modelPolynomial_degree K).le,
    ←pow_mul,show 3*2=5+1 by decide,pow_add,pow_one]
  ring

private theorem multiply_denominator {a b : Affine} (bn : b≠0) {f : FractionRing Affine}
    (E : f=algebraMap Affine (FractionRing Affine) a/algebraMap Affine (FractionRing Affine) b) :
    f*algebraMap Affine (FractionRing Affine) (base b.norm)=
      algebraMap Affine (FractionRing Affine) (a*star b) := by
  have G : base b.norm=b*star b := QuadraticAlgebra.algebraMap_norm_eq_mul_star b
  have bn' : algebraMap Affine (FractionRing Affine) b≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective Affine (FractionRing Affine)).ne bn
  rw [E,G,map_mul,map_mul]
  field_simp [bn']

/-- For an affine degree-zero Abel relation, the imaginary coefficient of
the finite logarithm has order at least three in the variable `1/x`.
This certifies regularity even after multiplication by a linear form in x. -/
theorem inactive_infinity_log_regular {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h true)^m)
    (c : Kˣ) (N : ℕ) :
    ∃ A B : S, infinity (logApprox (f : FractionRing Affine) c N).re=ps A ∧
      infinity (logApprox (f : FractionRing Affine) c N).im=(T:L)^3*ps B := by
  obtain ⟨a,b,an,bn,E,deg⟩ := equal_norm_degrees_of_zero_relation h m n f rel
  let w := a*star b
  let q := b.norm.map (Rat.castHom K)
  have bnn := affine_norm_nonzero bn
  have qn : q≠0 := Polynomial.map_ne_zero bnn
  obtain ⟨Re,Im⟩ := pair_coords_of_mul (K:=K) bnn (multiply_denominator bn E)
  have wn : w.norm.natDegree=2*b.norm.natDegree := by
    change (a*star b).norm.natDegree=_
    rw [map_mul,QuadraticAlgebra.norm_star,natDegree_mul (affine_norm_nonzero an) bnn,deg]
    omega
  have H := pole_degree_bounds w
  have Hr : (w.re.map (Rat.castHom K)).natDegree+0≤q.natDegree := by
    dsimp only [q]
    rw [natDegree_map,natDegree_map,add_zero]
    omega
  have Hi (nz : w.im.map (Rat.castHom K)≠0) :
      (w.im.map (Rat.castHom K)).natDegree+3≤q.natDegree := by
    have iz : w.im≠0 := by intro Z; rw [Z,Polynomial.map_zero] at nz; contradiction
    have I := H.2 iz
    dsimp only [q]
    rw [natDegree_map,natDegree_map]
    omega
  obtain ⟨A,AR⟩ := fraction_at_infinity (w.re.map (Rat.castHom K)) q qn 0 (fun _ => Hr)
  obtain ⟨B,BI⟩ := fraction_at_infinity (w.im.map (Rat.castHom K)) q qn 3 Hi
  have F : functionToPair K (f : FractionRing Affine)∈
      regularPairs infinity ((T:L)^3) infinityG infinity_eq := by
    refine ⟨A,B,?_,?_⟩
    · rw [Re]
      simpa only [pow_zero,one_mul] using AR
    · rw [Im]
      exact BI
  exact log_regular _ _ _ infinity_eq F c N

theorem linear_at_infinity (a b : K) :
    (T:L)*infinity (pRat (C a+C b*X))=ps (PowerSeries.C a*PowerSeries.X+PowerSeries.C b) := by
  have tn : (T:L)≠0 := T_nonzero
  simp only [map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X,infinity_C,infinity_X,
    ←scalar_eq,HahnSeries.ofPowerSeries_C,HahnSeries.ofPowerSeries_X]
  field_simp [tn]

/-- The rational-line infinity contribution in the global sum. -/
theorem inactive_infinity_resInfinity {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h true)^m)
    (c : Kˣ) (N : ℕ) (a b : K) :
    resInfinity ((logApprox (f : FractionRing Affine) c N).im*pRat (C a+C b*X))=0 := by
  obtain ⟨A,B,_,BI⟩ := inactive_infinity_log_regular h m n f rel c N
  let J := PowerSeries.C a*PowerSeries.X+PowerSeries.C b
  have E : infinity ((logApprox (f : FractionRing Affine) c N).im*pRat (C a+C b*X)) =
      (T:L)^2*ps (B*J) := by
    rw [map_mul,BI,ps_mul,←linear_at_infinity a b]
    ring
  rw [resInfinity_apply,E,←RatFunc.single_one_eq_pow 2,HahnSeries.coeff_single_mul,one_mul,
    ps_coeff_neg _ (by decide),neg_zero]

/-- The literal infinity summand of the global residue theorem vanishes. -/
theorem inactive_infinity_summand {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h true)^m)
    (c : Kˣ) (N : ℕ) (a b : K) {U : L} (hU : U≠0) :
    let W := logApprox (f : FractionRing Affine) c N
    residue (sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im))
      (squareSubst (infinity (pRat (C a+C b*X))))
      (((T:L)^5)⁻¹*squareSubst U) *(-2/T^3))=0 := by
  dsimp only
  rw [ramified_infinity_trace _ _ _ hU]
  exact inactive_infinity_resInfinity h m n f rel c N a b

#print axioms inactive_infinity_log_regular
#print axioms inactive_infinity_resInfinity
#print axioms inactive_infinity_summand

end
end MagicSquareCenter.MixedAbelInactiveCenters

