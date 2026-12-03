import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! The two oriented split-phase cubics and their rational traces. -/
namespace MagicSquareCenter.MixedFullRow

def cyc {R : Type*} [CommRing R] (h : R) := h^3+2*h^2-h-1
def other {R : Type*} [CommRing R] (h : R) := h^3+h^2-h-2
def K {R : Type*} [CommRing R] (n d : R) := 8*n^3+12*n^2*d-8*n*d^2-13*d^3
def L {R : Type*} [CommRing R] (n d : R) := 16*n^3+12*n^2*d-16*n*d^2-13*d^3

theorem trace_factors {R : Type*} [CommRing R] {h n d : R} (tr : 2*n*h=d*(h^2+1)) :
    h^3*K n d=d^3*cyc h*(h^3+h^2-2*h-1) ∧
    h^3*L n d=d^3*other h*(2*h^3+h^2-h-1) := by
  constructor
  · calc h^3*K n d=(2*n*h)^3+3*d*h*(2*n*h)^2-4*d^2*h^2*(2*n*h)-13*d^3*h^3 := by unfold K; ring
         _ = _ := by rw [tr]; unfold cyc; ring
  · calc h^3*L n d=2*(2*n*h)^3+3*d*h*(2*n*h)^2-8*d^2*h^2*(2*n*h)-13*d^3*h^3 := by unfold L; ring
         _ = _ := by rw [tr]; unfold other; ring

open Polynomial

/-- At the ramified prime the trace cubic need not give a nontrivial seventh root.
All physical center primes are 1 modulo 4, so 7 is absent. -/
theorem cyclotomic_prime {p : ℕ} (prime : p.Prime) (p7 : p≠7) {h : ZMod p} (root : cyc h=0) :
    p%7=1 ∨ p%7=6 := by
  let _ : Fact p.Prime := ⟨prime⟩
  let F := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) F
  have hn : h≠0 := by rintro rfl; simp [cyc] at root
  let x := h⁻¹
  have X : x^3+x^2-2*x-1=0 := by
    unfold x
    field_simp [hn]
    unfold cyc at root
    linear_combination -root
  let s := f x
  have SX : s^3+s^2-2*s-1=0 := by simpa only [s,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_zero] using congrArg f X
  obtain ⟨z,Z⟩ : ∃ z : F, z^2-s*z+1=0 := by
    let P : Polynomial F := Polynomial.X^2-C s*Polynomial.X+1
    have deg : P.degree=2 := by dsimp [P]; compute_degree!
    obtain ⟨z,Z⟩ := IsAlgClosed.exists_root P (by rw [deg]; decide)
    exact ⟨z,by simpa [Polynomial.IsRoot,P] using Z⟩
  have zn : z≠0 := by rintro rfl; simp at Z
  have SZ : s*z=z^2+1 := by linear_combination -Z
  have S7 : z^6+z^5+z^4+z^3+z^2+z+1=0 := by
    calc _ = (z^2+1)^3+(z^2+1)^2*z-2*(z^2+1)*z^2-z^3 := by ring
         _ = 0 := by rw [←SZ]; linear_combination z^3*SX
  have pow7 : z^7=1 := by linear_combination (z-1)*S7
  have nz7 : (7:F)≠0 := by
    have q : (7:ZMod p)≠0 := by
      intro q
      exact p7 ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 7)).mp
        ((ZMod.natCast_eq_zero_iff 7 p).mp q))
    exact_mod_cast (show f (7:ZMod p)≠0 from fun eq => q (f.injective (eq.trans f.map_zero.symm)))
  have z1 : z≠1 := by
    rintro rfl
    apply nz7
    linear_combination S7
  have ord : orderOf z = 7 := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp
    (orderOf_dvd_of_pow_eq_one pow7) |>.resolve_left (fun o => z1 (orderOf_eq_one_iff.mp o))
  have sp : s^p=s := by simp only [s,←map_pow,ZMod.pow_card]
  have frob := congrArg (frobenius F p) Z
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,frobenius_def,sp] at frob
  have test : (z^p-z)*(z^p*z-1)=0 := by linear_combination z*frob-(z^p)*Z
  rcases mul_eq_zero.mp test with same|inv
  · have eq : z^p=z := sub_eq_zero.mp same
    have W : z^(p-1)=1 := by
      apply mul_right_cancel₀ zn
      rw [one_mul,←pow_succ,show p-1+1=p by have := prime.pos; omega,eq]
    obtain ⟨m,M⟩ := ord ▸ orderOf_dvd_of_pow_eq_one W
    left; have := prime.pos; omega
  · have W : z^(p+1)=1 := by rw [pow_succ]; exact sub_eq_zero.mp inv
    obtain ⟨m,M⟩ := ord ▸ orderOf_dvd_of_pow_eq_one W
    right; omega

/-- The factor assignment need not be exclusive modulo 13. -/
theorem common_thirteen : cyc (5:ZMod 13)=0 ∧ other (5:ZMod 13)=0 ∧
    K (0:ZMod 13) 1=0 ∧ L (0:ZMod 13) 1=0 := by decide +kernel

#print axioms cyclotomic_prime
#print axioms trace_factors
#print axioms common_thirteen
end MagicSquareCenter.MixedFullRow
