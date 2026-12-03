import MagicSquareResearch.CircleVariableSplitLocal
import Mathlib.NumberTheory.PythagoreanTriples

/-! Primitive normalization, the complementary leg, and sign transport on the covers. -/
namespace MagicSquareCircleVariableSplit
open MagicSquareCoupled

def other {R : Type*} [CommRing R] (u v : R) :=
  (v^2-2*u*v-u^2)*(v^2+2*u*v-u^2)

theorem triangle_identity {R : Type*} [CommRing R] (u v : R) :
    (other u v)^2 + (4*off u v)^2 = (ht u v)^2 := by
  unfold other off ht; ring

/-- These are already primitive triangle coordinates, so the support is intrinsic:
its prime divisors are precisely those of the complementary leg and hypotenuse. -/
theorem primitive_triangle {u v : ℤ} (cp : IsCoprime u v) (opp : Odd (u+v)) :
    IsCoprime (other u v) (4*off u v) ∧ IsCoprime (4*off u v) (ht u v) := by
  obtain ⟨j,J⟩ := opp
  let a := v^2-u^2
  let b := 2*v*u
  have P : PythagoreanTriple a b (v^2+u^2) ∧ Int.gcd a b=1 :=
    PythagoreanTriple.coprime_classification.mpr ⟨v,u,Or.inl ⟨rfl,rfl⟩,Or.inl rfl,
      Int.isCoprime_iff_gcd_eq_one.mp cp.symm,by omega⟩
  have am : a%2=1 := by
    have hu : u^2%2=u%2 := by
      have h : u%2=0 ∨ u%2=1 := by omega
      rcases h with e|e <;> simp [pow_two,Int.mul_emod u u 2,e]
    have hv : v^2%2=v%2 := by
      have h : v%2=0 ∨ v%2=1 := by omega
      rcases h with e|e <;> simp [pow_two,Int.mul_emod v v 2,e]
    dsimp [a]; rw [Int.sub_emod,hu,hv]; omega
  have bm : b%2=0 := by dsimp [b]; rw [mul_assoc]; omega
  have Q : PythagoreanTriple (other u v) (4*off u v) (ht u v) ∧
      Int.gcd (other u v) (4*off u v)=1 := by
    apply PythagoreanTriple.coprime_classification.mpr
    refine ⟨a,b,Or.inl ⟨?_,?_⟩,Or.inl ?_,P.2,Or.inr ⟨am,bm⟩⟩ <;> dsimp [a,b,other,off,ht] <;> ring
  exact ⟨Int.isCoprime_iff_gcd_eq_one.mpr Q.2,Int.isCoprime_iff_gcd_eq_one.mpr (Q.1.coprime_of_coprime Q.2)⟩

theorem primitive_parameter {k : ℚ} (h : corners k) :
    ∃ u v : ℤ, IsCoprime u v ∧ Odd (u+v) ∧ k*ht (u:ℚ) v=4*off (u:ℚ) v := by
  obtain ⟨m,n,cp,par⟩ := (corners_iff_parameter k).mp h
  by_cases odd : Odd (m+n)
  · exact ⟨m,n,cp,odd,par⟩
  have one : Odd m ∨ Odd n := by
    by_contra! h
    have hu := cp.isUnit_of_dvd' (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp h.1))
      (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp h.2))
    exact (by decide : ¬ (2:ℤ) ∣ 1) (isUnit_iff_dvd_one.mp hu)
  obtain ⟨a,ma⟩ : Odd m := by
    rcases one with hm|hn
    · exact hm
    · by_contra hm
      exact odd ((Int.not_odd_iff_even.mp hm).add_odd hn)
  obtain ⟨b,nb⟩ : Odd n := by
    by_contra hn
    exact odd ((show Odd m from ⟨a,ma⟩).add_even (Int.not_odd_iff_even.mp hn))
  let u := a+b+1
  let v := a-b
  have em : m=u+v := by dsimp [u,v]; omega
  have en : n=u-v := by dsimp [u,v]; omega
  have cop : IsCoprime u v := by
    obtain ⟨x,y,h⟩ := cp
    exact ⟨x+y,x-y,by rw [em,en] at h; linear_combination h⟩
  refine ⟨u,v,cop,em ▸ (show Odd m from ⟨a,ma⟩),?_⟩
  rw [em,en] at par
  unfold ht off at par ⊢
  push_cast at par
  linear_combination par / 4

theorem rotated_parameter {R : Type*} [CommRing R] (m n : R) :
    ht (m+n) (n-m) = 4*ht m n ∧ off (m+n) (n-m)= -4*off m n := by
  unfold ht off
  constructor <;> ring

theorem transport (u v d m n : ℚ) :
    (IsSquare (d*quartic u v m n) ∧ IsSquare (d*partner u v m n)) ↔
      (IsSquare (-d*quartic u v (m+n) (n-m)) ∧ IsSquare (-d*partner u v (m+n) (n-m))) := by
  obtain ⟨A,B⟩ := rotation u v m n
  rw [A,B,neg_mul_neg,show -d*(-16*quartic u v m n)=(4:ℚ)^2*(d*quartic u v m n) by ring]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨b,(show IsSquare ((4:ℚ)^2) from ⟨4,by ring⟩).mul a⟩
  · rintro ⟨b,a⟩
    have hh := a.div (show IsSquare ((4:ℚ)^2) from ⟨4,by ring⟩)
    rw [show (4:ℚ)^2*(d*quartic u v m n)/4^2=d*quartic u v m n by ring] at hh
    exact ⟨hh,b⟩

theorem support_odd {u v : ℤ} (h : Odd (u+v)) : Odd (support u v) := by
  have H : ((u+v:ℤ):ZMod 2)=1 := by obtain ⟨k,h⟩ := h; rw [h]; push_cast; rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  push_cast at H
  have ht := (by decide +kernel : ∀ a b : ZMod 2, a+b=1 → support a b=1) (u:ZMod 2) v H
  by_contra nh
  have div := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp nh)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr div
  have Z : support (u:ZMod 2) v=0 := by simpa [support] using zero
  exact zero_ne_one (Z ▸ ht)

theorem support_nonzero {k u v : ℚ} (hk : k^2≠1) (h : ht u v≠0)
    (base : k*ht u v=4*off u v) : support u v≠0 := by
  intro z
  have h0 : u^2+v^2≠0 := by intro e; exact h (by simp [ht,show v^2+u^2=0 by linarith])
  have other0 := (mul_eq_zero.mp (show (u^2+v^2)*other u v=0 by unfold other; unfold support at z; linear_combination z)).resolve_left h0
  have E := triangle_identity u v
  rw [other0,←base,mul_pow,zero_pow (by decide),zero_add] at E
  exact hk ((mul_left_inj' (pow_ne_zero 2 h)).mp (by simpa using E : k^2*ht u v^2=1*ht u v^2))

theorem five_unit {u v d : ℤ} (hyp : (u:ZMod 5)^2+(v:ZMod 5)^2≠0)
    (divides : d.natAbs ∣ (support u v).natAbs) : (d:ZMod 5) ≠ 0 := by
  have H := (by decide +kernel : ∀ a b : ZMod 5, a^2+b^2≠0 → support a b≠0) u v hyp
  obtain ⟨t,eq⟩ := Int.natAbs_dvd_natAbs.mp divides
  have c := congrArg (fun x : ℤ => (x:ZMod 5)) eq
  intro zero
  apply H
  simpa [support,zero] using c

/-- Uniform arithmetic conditions on every signed twist in a nonbranch lift. -/
theorem filtered_classes {u v m n : ℤ} (parity : Odd (u+v)) (cop : IsCoprime m n)
    (nonbranch : quartic u v m n≠0) (sq : IsSquare (quartic u v m n*partner u v m n)) :
    ∃ d : ℤ, Squarefree d ∧ d.natAbs ∣ (support u v).natAbs ∧
      ((d:ZMod 8)=1 ∨ (d:ZMod 8)= -1) ∧
      ((u:ZMod 5)^2+(v:ZMod 5)^2≠0 → (d:ZMod 5)=1 ∨ (d:ZMod 5)= -1) ∧
      IsSquare (d*quartic u v m n) ∧ IsSquare (d*partner u v m n) := by
  obtain ⟨d,sf,dv,a,b⟩ := signed_classes cop nonbranch sq
  have D : d ∣ support u v := Int.natAbs_dvd_natAbs.mp dv
  have od : Odd d := by
    by_contra H
    exact (Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
      ((even_iff_two_dvd.mp (Int.not_odd_iff_even.mp H)).trans D))) (support_odd parity)
  refine ⟨d,sf,dv,dyadic_character parity cop od a b,?_,a,b⟩
  intro hi
  exact (by decide +kernel : ∀ t : ZMod 5, t≠0 → IsSquare t → t=1 ∨ t= -1) d
    (five_unit hi dv) (five_character hi cop a b)

#print axioms primitive_triangle
#print axioms primitive_parameter
#print axioms transport
#print axioms filtered_classes
end MagicSquareCircleVariableSplit
