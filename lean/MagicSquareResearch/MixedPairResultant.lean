import MagicSquareResearch.SquarefreeDoublePairGeometry

/-! The two cubic factors of the mixed projection resultant at a center prime. -/
namespace MagicSquareCenter.SquarefreeDoublePair

def mixedLeftCubic {R : Type*} [CommRing R] (n d : R) : R :=
  8*n^3+12*n^2*d-8*n*d^2-13*d^3

def mixedRightCubic {R : Type*} [CommRing R] (n d : R) : R :=
  16*n^3+12*n^2*d-16*n*d^2-13*d^3

private def qa (n d : ℤ) := d^3-8*n^2*(d+n)
private def qb (n d : ℤ) := -4*d^3-4*n^2*d-8*n^3
private def qc (n d : ℤ) := 4*d^3-8*n^2*d

private theorem cleared_projection {M a b : ℤ} {x y : ℚ}
    (P : PairData x (x+y) y (x-y))
    (ha : x*(M:ℚ)=(a:ℚ)) (hb : y*(M:ℚ)=(b:ℚ))
    (pos : P.s=2*P.r^2-1) :
    let n := P.r.num
    let d : ℤ := P.r.den
    qa n d*a^2+qb n d*a*b+qc n d*b^2=0 ∧
    d*(2*(d+n)*a^2+2*(d+n)*a*b+d*b^2)=(d^2-n^2)*M^2 := by
  have hr : P.r*(P.r.den:ℚ)=(P.r.num:ℚ) := by
    nth_rw 1 [←P.r.num_div_den]
    exact div_mul_cancel₀ _ (by exact_mod_cast P.r.den_ne_zero)
  have high : x^2+2*P.r*x*(x+y)+(x+y)^2=P.t^2 := P.high
  have low : y^2+2*(2*P.r^2-1)*y*(x-y)+(x-y)^2=4*P.r^2*P.t^2 := pos ▸ P.low
  dsimp only [qa,qb,qc]
  constructor
  · apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [←ha,←hb,←hr]
    linear_combination (P.r.den:ℚ)^3*(M:ℚ)^2*(low-4*P.r^2*high)
  · apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [←ha,←hb,←hr]
    linear_combination (P.r.den:ℚ)^2*(M:ℚ)^2*(high+P.circle)

-- Eliminate the two homogeneous quadratics, retaining the full power of M.
private theorem projection_divisor {n d M a b : ℤ}
    (Q : qa n d*a^2+qb n d*a*b+qc n d*b^2=0)
    (H : d*(2*(d+n)*a^2+2*(d+n)*a*b+d*b^2)=(d^2-n^2)*M^2) :
    M^2 ∣ (d*b)^3*(mixedLeftCubic n d*mixedRightCubic n d) := by
  let A := qa n d
  let B := qb n d
  let C := qc n d
  let D := 2*(d+n)
  let U := A*d-C*D
  let V := A*D-B*D
  let W := B*d-C*D
  let q := A*a^2+B*a*b+C*b^2
  let h := D*a^2+D*a*b+d*b^2
  let T := (U*b-V*a)*A-V*b*B
  have R : U^2-V*W=d^2*(mixedLeftCubic n d*mixedRightCubic n d) := by
    dsimp [U,V,W,D,A,B,C,qa,qb,qc,mixedLeftCubic,mixedRightCubic]
    ring
  have E : b^3*(U^2-V*W)=h*T+q*(V*b*D-(U*b-V*a)*D) := by
    dsimp [q,h,T,U,V,W]
    ring
  change q=0 at Q
  change d*h=(d^2-n^2)*M^2 at H
  rw [R,Q,zero_mul,add_zero] at E
  refine ⟨(d^2-n^2)*T,?_⟩
  calc
    _ = d*(b^3*(d^2*(mixedLeftCubic n d*mixedRightCubic n d))) := by ring
    _ = d*h*T := by rw [E,mul_assoc]
    _ = _ := by rw [H]; ring

/-- At every odd prime dividing neither high offset, the positive mixed
slope has integral real part locally. -/
private theorem regular_den {p : ℕ} (hp : p.Prime) (po : p≠2) {r : ℚ} {a b : ℤ}
    (hu : ¬(p:ℤ)∣a) (hv : ¬(p:ℤ)∣a+b)
    (Q : qa r.num r.den*a^2+qb r.num r.den*a*b+qc r.num r.den*b^2=0) :
    ¬(p:ℤ)∣(r.den:ℤ) := by
  intro hd
  let _ : Fact p.Prime := ⟨hp⟩
  have pd : p∣r.den := by exact_mod_cast hd
  have D := (ZMod.natCast_eq_zero_iff r.den p).mpr pd
  have N : (r.num:ZMod p)≠0 := by
    intro hn
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd r.num p).mp hn
    have bad : p∣r.num.natAbs.gcd r.den := Nat.dvd_gcd (Int.natCast_dvd.mp H) pd
    exact hp.ne_one (Nat.dvd_one.mp (r.reduced.gcd_eq_one ▸ bad))
  have A : (a:ZMod p)≠0 := fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have S : (a:ZMod p)+(b:ZMod p)≠0 := by
    rw [←Int.cast_add]
    exact fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have T : (2:ZMod p)≠0 := by
    intro h
    exact po ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h) |>.resolve_left hp.ne_one)
  have E := congrArg (Int.castRingHom (ZMod p)) Q
  dsimp [qa,qb,qc] at E
  push_cast at E
  rw [D] at E
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 T) (pow_ne_zero 3 N)) A) S)
    (by linear_combination -E)

/-- The congruence holds simultaneously to the fourth power of any divisor
of the center root whose prime factors avoid the three indicated offsets. -/
theorem mixed_full_divisor_resultant {e : ℕ} (he : e≠0) {a b : ℤ}
    (P : PairData ((a:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)
      ((b:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2-(b:ℚ)/(e:ℚ)^2))
    (pos : P.s=2*P.r^2-1) {k : ℕ} (ke : k∣e)
    (regular : ∀ p : ℕ, p.Prime → p∣k → p≠2 ∧ ¬(p:ℤ)∣a ∧ ¬(p:ℤ)∣b ∧ ¬(p:ℤ)∣a+b) :
    k.Coprime P.r.den ∧ (k:ℤ)^4∣mixedLeftCubic P.r.num (P.r.den:ℤ)*mixedRightCubic P.r.num (P.r.den:ℤ) := by
  let M := (e:ℤ)^2
  have m : M≠0 := pow_ne_zero 2 (by exact_mod_cast he)
  have scale : (M:ℚ)=(e:ℚ)^2 := by simp [M]
  have en : (e:ℚ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast he)
  have xa : ((a:ℚ)/(e:ℚ)^2)*(M:ℚ)=(a:ℚ) := by rw [scale]; exact div_mul_cancel₀ _ en
  have yb : ((b:ℚ)/(e:ℚ)^2)*(M:ℚ)=(b:ℚ) := by rw [scale]; exact div_mul_cancel₀ _ en
  have equations := cleared_projection P xa yb pos
  have nd : k.Coprime P.r.den := by
    apply Nat.coprime_of_dvd
    intro p hp pk
    obtain ⟨po,ha,_,hs⟩ := regular p hp pk
    exact_mod_cast regular_den hp po ha hs equations.1
  have nb : k.Coprime b.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp pk divisor
    exact (regular p hp pk).2.2.1 (Int.natCast_dvd.mpr divisor)
  have copB : IsCoprime (k:ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using nb)
  have cop : IsCoprime (k:ℤ) ((P.r.den:ℤ)*b) := nd.isCoprime.mul_right copB
  have kd : (k:ℤ)^4∣M^2 := by
    change (k:ℤ)^4∣((e:ℤ)^2)^2
    rw [←pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast ke) 4
  exact ⟨nd,(cop.pow_left.pow_right).dvd_of_dvd_mul_left (kd.trans (projection_divisor equations.1 equations.2))⟩

/-- The fourth power of every unbalanced prime of the center root divides
the product of the two indicated cubic forms in the reduced numerator and
denominator of the same high-pair parameter. -/
theorem mixed_full_prime_resultant {e : ℕ} (he : e≠0) {a b : ℤ}
    (P : PairData ((a:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)
      ((b:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2-(b:ℚ)/(e:ℚ)^2))
    (pos : P.s=2*P.r^2-1) {p : ℕ} (hp : p.Prime) (po : p≠2) (pe : p∣e)
    (ha : ¬(p:ℤ)∣a) (hb : ¬(p:ℤ)∣b) (hs : ¬(p:ℤ)∣a+b) :
    ¬p∣P.r.den ∧ (p:ℤ)^4∣mixedLeftCubic P.r.num (P.r.den:ℤ)*mixedRightCubic P.r.num (P.r.den:ℤ) := by
  have H := mixed_full_divisor_resultant he P pos pe (by
    intro l hl lp
    have eq : l=p := (Nat.dvd_prime hp).mp lp |>.resolve_left hl.ne_one
    subst l
    exact ⟨po,ha,hb,hs⟩)
  exact ⟨hp.coprime_iff_not_dvd.mp H.1,H.2⟩

#print axioms mixed_full_divisor_resultant
#print axioms mixed_full_prime_resultant
end MagicSquareCenter.SquarefreeDoublePair
