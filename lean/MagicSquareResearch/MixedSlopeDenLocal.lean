import MagicSquareResearch.MixedPairResultant
import MagicSquareResearch.CenterOffsetDenominatorProfile
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Exact local denominator exponents for the positive mixed slope. -/
namespace MagicSquareCenter.SquarefreeDoublePair

open Polynomial

private theorem quadratic_integer {x : ℚ} {b c : ℤ}
    (eq : x^2+(b:ℚ)*x+(c:ℚ)=0) : ∃ n : ℤ, (n:ℚ)=x := by
  let f : ℤ[X] := X^2+(C b*X+C c)
  have monic : f.Monic := by
    apply monic_X_pow_add
    exact degree_linear_lt
  exact isInteger_of_is_root_of_monic monic (by simpa [f,add_assoc] using eq)

private theorem div_rep_factorization {r : ℚ} {m p : ℕ} {n : ℤ}
    (m0 : m≠0) (hn : ¬(p:ℤ) ∣ n)
    (R : r = (n:ℚ)/(m:ℚ)) : r.den.factorization p = m.factorization p := by
  obtain ⟨k,N,M⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den n
    (d := (m:ℤ)) (by exact_mod_cast m0)
  simp only [Int.cast_natCast] at N M
  rw [← R] at N M
  have K : ¬p ∣ k.natAbs := fun h =>
    hn (N ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mpr h) _)
  have E : m = k.natAbs*r.den := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs M
  have k0 : k.natAbs ≠ 0 := fun h => m0 (by simp [E,h])
  conv_rhs => rw [E]
  rw [Nat.factorization_mul k0 r.den_ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd K,zero_add]

theorem den_dvd_of_high {e : ℕ} (he : 0<e) {a c : ℤ} {r : ℚ}
    (H : r^2+2*r*normalizedCorner e a*normalizedCorner e c+
      (normalizedCorner e a)^2+(normalizedCorner e c)^2=1) :
    r.den ∣ e^4 := by
  let m := (e:ℚ)^4
  have e0 : (e:ℚ)≠0 := by positivity
  have E := H
  unfold normalizedCorner at E
  field_simp [e0] at E
  have Q : (m*r)^2+((2*a*c:ℤ):ℚ)*(m*r)+
      (((a^2+c^2-(e:ℤ)^4)*(e:ℤ)^4:ℤ):ℚ)=0 := by
    dsimp [m]
    push_cast
    linear_combination (e:ℚ)^4 * E
  obtain ⟨n,N⟩ := quadratic_integer Q
  have R : r=(n:ℚ)/((e:ℤ)^4:ℤ) := by
    apply (eq_div_iff (by push_cast; positivity)).mpr
    push_cast
    simpa [m,mul_comm] using N.symm
  have D := Rat.den_dvd n ((e:ℤ)^4)
  rw [Rat.divInt_eq_div,←R] at D
  exact_mod_cast D

theorem balanced_den {e p : ℕ} (he : 0<e) (sf : Squarefree e)
    (hp : p.Prime) (pe : p∣e) {a c : ℤ} {r : ℚ}
    (ha : (p:ℤ)^2 ∣ a) (hc : ¬(p:ℤ) ∣ c)
    (H : r^2+2*r*normalizedCorner e a*normalizedCorner e c+
      (normalizedCorner e a)^2+(normalizedCorner e c)^2=1) :
    r.den.factorization p = 2 := by
  obtain ⟨f,EF⟩ := pe
  obtain ⟨A,EA⟩ := ha
  have fp : 0<f := Nat.pos_of_ne_zero (fun Z => he.ne' (by simp [EF,Z]))
  have pf : ¬p∣f := by
    intro D
    exact (Nat.squarefree_iff_prime_squarefree.mp sf p hp)
      (EF ▸ Nat.mul_dvd_mul_left p D)
  let m := p^2*f^4
  let W : ℤ := a^2+c^2-(e:ℤ)^4
  let u := normalizedCorner e a
  let v := normalizedCorner e c
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have f0 : (f:ℚ) ≠ 0 := by positivity
  have e0 : (e:ℚ) ≠ 0 := by positivity
  have m0 : m≠0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ fp.ne')
  have ME : (m:ℚ)=(e:ℚ)^2*(f:ℚ)^2 := by
    rw [EF]
    push_cast [m]
    ring
  have XY : 2*u*v*(m:ℚ) = ((2*A*c:ℤ):ℚ) := by
    dsimp [u,v,normalizedCorner]
    rw [EA,EF]
    push_cast [m]
    field_simp
  have T : (W:ℚ)*(f:ℚ)^4=(m:ℚ)^2*(u^2+v^2-1) := by
    rw [ME]
    dsimp [u,v,normalizedCorner,W]
    push_cast
    field_simp
  have Q : ((m:ℚ)*r)^2+((2*A*c:ℤ):ℚ)*((m:ℚ)*r)+
      ((W*(f:ℤ)^4:ℤ):ℚ)=0 := by
    change r^2+2*r*u*v+u^2+v^2=1 at H
    push_cast
    push_cast at XY
    linear_combination (m:ℚ)^2*H-r*(m:ℚ)*XY+T
  obtain ⟨n,N⟩ := quadratic_integer Q
  rw [←N] at Q
  have QZ : n^2+2*A*c*n+W*(f:ℤ)^4=0 := by exact_mod_cast Q
  have nn : ¬(p:ℤ)∣n := by
    intro div
    let _ : Fact p.Prime := ⟨hp⟩
    have zn := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr div
    have za := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr
      ((dvd_pow_self _ (by decide : 2≠0)).trans (show (p:ℤ)^2 ∣ a from ⟨A,EA⟩))
    have ze := (ZMod.natCast_eq_zero_iff e p).mpr (EF ▸ dvd_mul_right p f)
    have zc : (c:ZMod p)≠0 := fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h)
    have zf : (f:ZMod p)≠0 := fun h => pf ((ZMod.natCast_eq_zero_iff f p).mp h)
    have E := congrArg (Int.castRingHom (ZMod p)) QZ
    dsimp [W] at E
    push_cast at E
    exact (mul_ne_zero (pow_ne_zero 2 zc) (pow_ne_zero 4 zf))
      (by simpa [zn,za,ze] using E)
  have R : r = (n:ℚ)/(m:ℚ) := by
    rw [N,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast m0)]
  rw [div_rep_factorization m0 nn R]
  dsimp [m]
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ fp.ne'),
    Finsupp.add_apply,Nat.factorization_pow_self hp,Nat.factorization_pow,
    Finsupp.smul_apply,Nat.factorization_eq_zero_of_not_dvd pf,smul_zero,add_zero]

#print axioms balanced_den
end MagicSquareCenter.SquarefreeDoublePair
