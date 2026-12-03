import MagicSquareResearch.ThreePrimeSharedEdgeJointPhaseForms

/-! Scale the integer Gaussian identities to rational norm-one phases. -/
namespace ThreePrimeResidual.SharedEdge.JointPhase
open EFEProjective (scalar)
open JointInterior (retainedSum sharedDifference reducedBlocks)

def ofGaussian : G →+* QI where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]

@[simp] theorem ofGaussian_re (z : G) : (ofGaussian z).re=(z.re:ℚ) := rfl
@[simp] theorem ofGaussian_im (z : G) : (ofGaussian z).im=(z.im:ℚ) := rfl

theorem ofGaussian_injective : Function.Injective ofGaussian := by
  intro X Y H
  ext
  · have E := congrArg QuadraticAlgebra.re H
    simpa only [ofGaussian_re,Int.cast_inj] using E
  · have E := congrArg QuadraticAlgebra.im H
    simpa only [ofGaussian_im,Int.cast_inj] using E

@[simp] theorem ofGaussian_star (z : G) : ofGaussian (star z)=star (ofGaussian z) := by
  ext <;> simp

private theorem norm_cast (z : G) : (ofGaussian z).norm=(normZ z:ℚ) := by
  simp [QuadraticAlgebra.norm_def,normZ,pow_two]

def normalized (m : ℚ) (z : G) : QI := scalar m⁻¹ * ofGaussian z

def phase (p : ℕ) (P : G) : QI := normalized ((p:ℚ)^2) (P^4)

theorem normalized_injective {m : ℚ} (hm : m≠0) : Function.Injective (normalized m) := by
  intro X Y h
  have U : IsUnit (scalar m⁻¹ : QI) := ((isUnit_iff_ne_zero.mpr (inv_ne_zero hm)).map _)
  exact ofGaussian_injective (U.mul_right_inj.mp h)

theorem normalized_star (m : ℚ) (z : G) : normalized m (star z)=star (normalized m z) := by
  simp [normalized,star_mul,mul_comm]

theorem normalized_square (m : ℚ) (z : G) : (normalized m z)^2=normalized (m^2) (z^2) := by
  simp only [normalized,mul_pow,←map_pow,inv_pow]

theorem norm_phase {p : ℕ} (hp : p≠0) {P : G} (N : normZ P=p) :
    (phase p P).norm=1 := by
  simp only [phase,normalized,map_mul,QuadraticAlgebra.norm_algebraMap,norm_cast,normZ_pow,N,
    Int.cast_pow,Int.cast_natCast]
  have p0 : (p:ℚ)≠0 := by exact_mod_cast hp
  field_simp [p0]

theorem norm_side (z : QI) (b : Bool) : (side z b).norm=z.norm := by
  cases b <;> simp [side,QuadraticAlgebra.norm_star]

theorem norm_rephased (g : Move) {z w : QI} (Z : z.norm=1) (W : w.norm=1) :
    (rephased g z w).1.norm=1 ∧ (rephased g z w).2.norm=1 := by
  rcases g with ⟨r,p,q,c,s⟩
  cases r <;> simp [rephased,norm_side,Z,W]

theorem side_phase (p : ℕ) (P : G) (b : Bool) :
    side (phase p P) b=normalized ((p:ℚ)^2) ((SharedCornerBalanced.side P b)^4) := by
  cases b <;> simp [phase,side,SharedCornerBalanced.side,←normalized_star,star_pow]

theorem phase_product {p q : ℕ} (hp : p≠0) (hq : q≠0) (P Q : G) (a b : Bool) :
    side (phase p P) a * side (phase q Q) b =
      normalized (((p:ℚ)*(q:ℚ))^2)
        ((SharedCornerBalanced.side P a)^4*(SharedCornerBalanced.side Q b)^4) := by
  rw [side_phase,side_phase]
  simp only [normalized,map_mul]
  have S : scalar (((p:ℚ)*(q:ℚ))^2)⁻¹ =
      (scalar ((p:ℚ)^2)⁻¹ : QI)*scalar ((q:ℚ)^2)⁻¹ := by
    rw [←map_mul]
    congr 1
    have p0 : (p:ℚ)≠0 := by exact_mod_cast hp
    have q0 : (q:ℚ)≠0 := by exact_mod_cast hq
    field_simp [p0,q0]
  rw [S]
  ring

theorem normalized_blocks {p q : ℕ} (hp : p≠0) (hq : q≠0) (P Q : G)
    (o : Orientation) (i : Fin 3) :
    blocks (phase p P) (phase q Q) o i =
      normalized ((((p:ℚ)*(q:ℚ))^2)^2) (reducedBlocks P Q o.1 o.2.1 i) := by
  rw [blocks,phase_product hp hq,normalized_square]
  simp only [reducedBlocks,mul_pow,←pow_mul,Nat.reduceMul]

theorem normalized_test {m : ℤ} (hm : m≠0) {B : Fin 3 → G} {e : Fin 3 → ℤ} {X : G}
    (H : ((sharedDifference e B*star (retainedSum e B)).im)^2 =
       m^2*normZ (retainedSum e B)*X.im^2) :
    test (fun i => normalized ((m:ℚ)^2) (B i)) (fun i => (e i:ℚ)) (normalized (m:ℚ) X).im=0 := by
  have K := congrArg (Int.castRingHom ℚ) H
  simp only [map_mul,map_pow,Int.coe_castRingHom] at K
  simp only [normZ,retainedSum,sharedDifference,Zsqrtd.im_mul,Zsqrtd.re_mul,Zsqrtd.re_add,
    Zsqrtd.re_sub,Zsqrtd.im_add,Zsqrtd.im_sub,Zsqrtd.re_star,Zsqrtd.im_star,Zsqrtd.re_intCast,
    Zsqrtd.im_intCast,mul_zero,zero_mul,add_zero] at K
  push_cast at K
  simp only [test,normalized,EFEProjective.scalar_re,EFEProjective.scalar_im,ofGaussian_re,ofGaussian_im]
  have m0 : (m:ℚ)≠0 := by exact_mod_cast hm
  field_simp [m0]
  linear_combination K

#print axioms norm_phase
#print axioms normalized_blocks
#print axioms normalized_test
end ThreePrimeResidual.SharedEdge.JointPhase

