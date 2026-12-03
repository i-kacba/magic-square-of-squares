import MagicSquareResearch.Circle289
import MagicSquareResearch.Circle289CoupledLocal

/-! Transfer the joint restrictions to the two final square tests of the rational fiber. -/
namespace MagicSquareCircle289Coupled
open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCoupled

private def fixedTriangle : Triangle where
  a := 161
  b := 240
  h := 289
  pos := by decide
  circle := by norm_num
  primitive := by
    intro p hp h
    have cop : IsCoprime (161:ℤ) 240 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    have one : (p:ℤ) ∣ 1 := isUnit_iff_dvd_one.mp (cop.isUnit_of_dvd' h.1 h.2)
    exact hp.not_dvd_one (by exact_mod_cast one)

private theorem lcm_squares {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a^2).lcm (b^2) = (a.lcm b)^2 := by
  apply Nat.factorization_inj (Nat.lcm_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
    (pow_ne_zero _ (Nat.lcm_ne_zero ha hb))
  rw [Nat.factorization_lcm (pow_ne_zero _ ha) (pow_ne_zero _ hb),
    Nat.factorization_pow (a.lcm b) 2, Nat.factorization_lcm ha hb,
    Nat.factorization_pow a 2, Nat.factorization_pow b 2]
  ext p
  simp only [Finsupp.sup_apply, Finsupp.smul_apply, nsmul_eq_mul, mul_max]

private theorem den_square {x : ℚ} (h : corners x) : IsSquare x.den := by
  simpa using (Rat.isSquare_iff.mp h.2).2

private theorem scale_tests (S : Triangle)
    (sa : corners ((161*S.a:ℤ)/(289*S.h:ℚ))) (sb : corners ((240*S.b:ℤ)/(289*S.h:ℚ))) :
    ∃ n : ℕ, S.h=n^2 ∧ Pair ((289:ℤ)*S.h) (161*S.a) ∧ Pair ((289:ℤ)*S.h) (240*S.b) := by
  let m := 289*S.h
  let u := ((161*S.a:ℤ):ℚ)/(m:ℚ)
  let v := ((240*S.b:ℤ):ℚ)/(m:ℚ)
  have au : corners u := by simpa [m,u] using sa
  have bv : corners v := by simpa [m,v] using sb
  have hl := pair_den fixedTriangle S
  have hlcm : u.den.lcm v.den=m := by simpa [fixedTriangle,u,v,m] using hl
  obtain ⟨a,ha⟩ := (den_square au).exists_sq
  obtain ⟨b,hb⟩ := (den_square bv).exists_sq
  have an := fun h : a=0 => u.den_ne_zero (by simp [ha,h])
  have bn := fun h : b=0 => v.den_ne_zero (by simp [hb,h])
  have he : m=(a.lcm b)^2 := by rw [← hlcm,ha,hb,lcm_squares an bn]
  have sq : IsSquare (m:ℚ) := Rat.isSquare_natCast_iff.mpr ((isSquare_iff_exists_sq _).mpr ⟨_,he⟩)
  have hs : IsSquare (S.h:ℚ) := by
    have c := sq.div (show IsSquare (289:ℚ) from ⟨17,by norm_num⟩)
    have heq : (m:ℚ)/289=(S.h:ℚ) := by push_cast [m]; ring
    rwa [heq] at c
  obtain ⟨n,hn⟩ := (Rat.isSquare_natCast_iff.mp hs).exists_sq
  have hm : (m:ℚ) ≠ 0 := by
    dsimp only [m]
    exact_mod_cast (Nat.mul_ne_zero (by decide : (289:ℕ) ≠ 0) S.pos.ne')
  have scale (t : ℤ) (ht : corners ((t:ℚ)/(m:ℚ))) : Pair (m:ℤ) t := by
    have hp := sq.mul ht.2
    have hn' := sq.mul ht.1
    have ep : (m:ℚ)*(1+(t:ℚ)/(m:ℚ))=(m:ℚ)+t := by field_simp
    have en : (m:ℚ)*(1-(t:ℚ)/(m:ℚ))=(m:ℚ)-t := by field_simp
    rw [ep] at hp
    rw [en] at hn'
    exact ⟨Rat.isSquare_intCast_iff.mp (by simpa using hp),
      Rat.isSquare_intCast_iff.mp (by simpa using hn')⟩
  exact ⟨n,hn,by simpa [m] using scale _ au,by simpa [m] using scale _ bv⟩

/-- Both final square tests on the fixed rational fiber impose new odd-prime
conditions on its primitive integral second triangle. -/
theorem restricted_lift_289 {z w r s : ℚ} (circ : z^2+w^2=1)
    (rp : 0<r) (sp : 0<s) (er : r^2=83521-25921*z^2) (es : s^2=25921+57600*z^2)
    (tr : IsSquare (2*(1+r/289))) (ts : IsSquare (2*(1+s/289))) :
    ∃ (S : Triangle) (n : ℕ), S.h=n^2 ∧ (S.a:ℚ)=S.h*z ∧ (S.b:ℚ)=S.h*w ∧
      ¬97 ∣ n ∧ (79:ℤ) ∣ S.a*S.b ∧ (97:ℤ) ∣ S.a*S.b ∧
      IsSquare (S.a:ZMod 17) ∧ IsSquare (S.b:ZMod 17) ∧
      (¬17 ∣ n → (289:ℤ) ∣ S.a ∨ (289:ℤ) ∣ S.b) := by
  obtain ⟨ha,hb⟩ := (MagicSquareCircle289.lift_289 circ).mpr ⟨r,s,rp,sp,er,es,tr,ts⟩
  obtain ⟨S,az,bw⟩ := lift_circle circ
  have h0 : (S.h:ℚ) ≠ 0 := by exact_mod_cast S.pos.ne'
  have normalized (d k : ℤ) {q : ℚ} (e : (d:ℚ)=S.h*q) :
      (((k*d:ℤ):ℚ)/(289*S.h:ℚ))=(k:ℚ)*q/289 := by
    push_cast
    rw [e]
    field_simp
  have ha' : corners (((161*S.a:ℤ):ℚ)/(289*S.h:ℚ)) := by rwa [normalized _ _ az]
  have hb' : corners (((240*S.b:ℤ):ℚ)/(289*S.h:ℚ)) := by rwa [normalized _ _ bw]
  obtain ⟨n,hn,pa,pb⟩ := scale_tests S ha' hb'
  obtain ⟨sqA,sqB⟩ := leg_square_residues17 S pa pb
  obtain ⟨n97,cd97⟩ := leg_divisibility97 S hn pa pb
  exact ⟨S,n,hn,az,bw,n97,leg_divisibility79 S hn pa pb,cd97,sqA,sqB,
    fun h => leg_divisibility17 S hn h pa pb⟩

#print axioms restricted_lift_289

end MagicSquareCircle289Coupled
