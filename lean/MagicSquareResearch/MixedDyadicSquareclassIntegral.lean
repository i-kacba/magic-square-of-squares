import MagicSquareResearch.MixedDyadicDivisorsLift
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Integral coordinates and square obstructions in the two ramified quadratic algebras. -/
namespace MagicSquareCenter.MixedDyadicSquareclass
open MixedDyadicDivisors
noncomputable section

abbrev inc : O →+* Q := PadicInt.Coe.ringHom
abbrev res (n : ℕ) := PadicInt.toZModPow (p:=2) n
abbrev mod8 : O →+* ZMod 8 := res 3
abbrev B {R : Type*} [CommRing R] (m : R) := QuadraticAlgebra R m 0

def base {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : R) :
    B m →+* B (φ m) where
  toFun x := ⟨φ x.re,φ x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext; exact map_one φ; exact map_zero φ
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_add,map_mul]

theorem res_dvd {n : ℕ} {a b : O} (h : res n a=res n b) : (2:O)^n ∣ a-b := by
  have H : a-b ∈ RingHom.ker (res n) := by rw [RingHom.mem_ker,map_sub,h,sub_self]
  rwa [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at H

theorem integral_sq {q : Q} {w : O} (eq : q^2=inc w) : ∃ t : O, inc t=q := by
  have H : ‖q‖^2≤1 := by rw [←norm_pow,eq]; exact PadicInt.norm_le_one w
  exact ⟨⟨q,(sq_le_sq₀ (norm_nonneg q) zero_le_one).mp (by simpa using H)⟩,rfl⟩

private theorem scale (x : Q) : ∃ n : ℕ, ∃ a : O, inc a=2^n*x := by
  obtain ⟨u,v,nv,H⟩ := IsFractionRing.div_surjective O x
  have nz : v≠0 := mem_nonZeroDivisors_iff_ne_zero.mp nv
  let e := PadicInt.unitCoeff nz
  have HE : v=(e:O)*2^v.valuation := PadicInt.unitCoeff_spec nz
  change inc u / inc v=x at H
  refine ⟨v.valuation,u*(↑e⁻¹:O),?_⟩
  have eq : inc v=inc (e:O)*2^v.valuation := by simpa only [map_mul,map_pow,map_ofNat] using congrArg inc HE
  have unit : inc (↑e⁻¹:O)*inc (e:O)=1 := by rw [←map_mul,Units.inv_mul,map_one]
  rw [←H,map_mul,eq]
  field_simp [show inc (e:O)≠0 from (e.isUnit.map inc).ne_zero]; linear_combination inc u * unit

/-- A primitive pair cannot have norm divisible by four in either integral basis. -/
private theorem divide_coords {m a b w : O} (M : mod8 m=6 ∨ mod8 m=7)
    (H : a^2-m*b^2=4*w) : 2∣a ∧ 2∣b := by
  have h := congrArg mod8 H
  simp only [map_pow,map_sub,map_mul,map_ofNat] at h
  have test : ∀ M A B W : ZMod 8, (M=6 ∨ M=7) → A^2-M*B^2=4*W →
      (A.val%2=0 ∧ B.val%2=0) := by decide +kernel
  obtain ⟨A,B'⟩ := test _ _ _ _ M h
  have ev (s : O) (hs : (mod8 s).val%2=0) : (2:O)∣s := by
    let l : ℕ := (mod8 s).val
    have rr : mod8 s=mod8 (l:O) := by simp [l]
    obtain ⟨c,C⟩ := res_dvd (n:=3) rr
    refine ⟨(↑(l/2):O)+4*c,?_⟩
    have n : l=2*(l/2) := by dsimp [l]; omega
    have N : (l:O)=2*(↑(l/2):O) := by exact_mod_cast n
    linear_combination C + N
  exact ⟨ev a A,ev b B'⟩

theorem integral_norm {m w : O} {r s : Q} (M : mod8 m=6 ∨ mod8 m=7)
    (N : r^2-inc m*s^2=inc w) : ∃ a b : O, inc a=r ∧ inc b=s := by
  obtain ⟨n,a,A⟩ := scale r
  obtain ⟨k,b,B'⟩ := scale s
  have down (j : ℕ) (u v : O) (U : inc u=2^j*r) (V : inc v=2^j*s) :
      ∃ a b : O, inc a=r ∧ inc b=s := by
    induction j generalizing u v with
    | zero => exact ⟨u,v,by simpa using U,by simpa using V⟩
    | succ j ih =>
      have I : u^2-m*v^2=4*((2^j)^2*w) := by
        apply (show Function.Injective inc from Subtype.coe_injective)
        simp only [map_sub,map_mul,map_pow,map_ofNat,U,V,pow_succ]
        linear_combination 4*((2:Q)^j)^2*N
      obtain ⟨⟨u',hu⟩,⟨v',hv⟩⟩ := divide_coords M I
      rw [hu,map_mul,map_ofNat,pow_succ] at U
      rw [hv,map_mul,map_ofNat,pow_succ] at V
      exact ih u' v' (by linear_combination U/2) (by linear_combination V/2)
  exact down (n+k) (2^k*a) (2^n*b)
    (by simp only [map_mul,map_pow,map_ofNat,A,pow_add]; ring)
    (by simp only [map_mul,map_pow,map_ofNat,B',pow_add]; ring)

/-- Every square root of an integral element has integral coordinates. -/
theorem square_reduces {m : O} (M : mod8 m=6 ∨ mod8 m=7) (x : B m)
    (S : IsSquare (base inc m x)) : IsSquare (base mod8 m x) := by
  obtain ⟨v,V⟩ := S.exists_sq
  have h := congrArg QuadraticAlgebra.norm V
  have H : inc (x.re^2-m*x.im^2) = (v.re^2-inc m*v.im^2)^2 := by
    simpa [QuadraticAlgebra.norm_def,base,map_pow,map_sub,map_mul,pow_two,mul_assoc,mul_comm,mul_left_comm] using h
  obtain ⟨w,W⟩ := integral_sq H.symm
  obtain ⟨r,s,R,S'⟩ := integral_norm M W.symm
  let t : B m := ⟨r,s⟩
  have E : base inc m t=v := by ext <;> first | exact R | exact S'
  have emb : Function.Injective (base inc m) := by
    intro x y h
    ext
    · exact Subtype.coe_injective (congrArg QuadraticAlgebra.re h)
    · exact Subtype.coe_injective (congrArg QuadraticAlgebra.im h)
  have sq : x=t^2 := emb (by rw [map_pow,E,V])
  exact (isSquare_iff_exists_sq _).mpr ⟨_,by rw [sq,map_pow]⟩

#print axioms square_reduces
end
end MagicSquareCenter.MixedDyadicSquareclass
