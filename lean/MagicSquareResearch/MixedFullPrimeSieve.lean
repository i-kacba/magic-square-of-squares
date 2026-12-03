import MagicSquareResearch.MixedPairHalf
import MagicSquareResearch.MixedPairResultant

/-! Reduction of the positive mixed certificate at a full prime of the center. -/

namespace MagicSquareCenter.MixedFullPrimeSieve

open SquarefreeDoublePair MixedPairHalf
open ThreePrimeResidual ThreePrimeResidual.Physical

def quarticForm {R : Type*} [CommRing R] (n d : R) : R :=
  4*n^4-12*n^3*d-15*n^2*d^2+12*n*d^3+12*d^4

def SquareTests {R : Type*} [CommRing R] (r : R) : Prop :=
  IsSquare (quarticForm r 1) ∧ IsSquare (2*(1+r)) ∧ IsSquare (2*(1-r))

def Allowed {p : ℕ} (r : ZMod p) : Prop :=
  (mixedLeftCubic r 1=0 ∨ mixedRightCubic r 1=0) ∧ SquareTests r

noncomputable def residue {p : ℕ} (hp : p.Prime) (r : ℚ) : ZMod p :=
  letI : Fact p.Prime := ⟨hp⟩
  (r.num:ZMod p)/(r.den:ZMod p)

private theorem fraction_root_mod {p : ℕ} [Fact p.Prime] {n d : ℤ}
    (hd : (d:ZMod p)≠0) {q : ℚ} (E : (n:ℚ)/(d:ℚ)=q^2) :
    (q.den:ZMod p)≠0 ∧
      (n:ZMod p)/(d:ZMod p)=((q.num:ZMod p)/(q.den:ZMod p))^2 := by
  have dq : (d:ℚ)≠0 := by
    exact_mod_cast (show d≠0 from fun z => hd (by simp [z]))
  have qd : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  rw [←q.num_div_den] at E
  have EI : n*(q.den:ℤ)^2=d*q.num^2 := by
    rw [div_pow] at E
    have C := (div_eq_div_iff dq (pow_ne_zero 2 qd)).mp E
    rw [mul_comm _ (d:ℚ)] at C
    exact_mod_cast C
  have E : (n:ZMod p)*(q.den:ZMod p)^2=(d:ZMod p)*(q.num:ZMod p)^2 := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ZMod p)) EI
  have qD : (q.den:ZMod p)≠0 := by
    intro z
    have qN : (q.num:ZMod p)=0 := by
      by_contra nz
      apply mul_ne_zero hd (pow_ne_zero 2 nz)
      simpa only [z,zero_pow (by decide : 2≠0),mul_zero] using E.symm
    have N : p∣q.num.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp qN)
    have D : p∣q.den := (ZMod.natCast_eq_zero_iff _ _).mp z
    have H := Nat.dvd_gcd N D
    rw [q.reduced.gcd_eq_one] at H
    exact (Fact.out : p.Prime).not_dvd_one H
  refine ⟨qD,?_⟩
  rw [div_pow]
  exact (div_eq_div_iff hd (pow_ne_zero 2 qD)).mpr (by simpa only [mul_comm] using E)

private theorem square_of_fraction_mod {p : ℕ} [Fact p.Prime] {n d : ℤ}
    (hd : (d:ZMod p)≠0) (h : IsSquare ((n:ℚ)/(d:ℚ))) :
    IsSquare ((n:ZMod p)/(d:ZMod p)) := by
  obtain ⟨q,hq⟩ := h.exists_sq
  exact (isSquare_iff_exists_sq _).mpr ⟨_,(fraction_root_mod hd hq).2⟩

private theorem half_squares {r t : ℚ} (circ : CircleTest r t)
    (half : IsSquare (1+(t/(1+r))^2)) :
    IsSquare (2*(1+r)) ∧ IsSquare (2*(1-r)) := by
  let S := 1+(t/(1+r))^2
  have c := circ.2.2
  have hn : 1+r≠0 := by
    intro h
    exact circ.2.1 (by nlinarith only [c,h, sq_nonneg (1+r)])
  have T : (t/(1+r))^2*(1+r)^2=t^2 := by
    rw [←mul_pow,div_mul_cancel₀ _ hn]
  have A : (1+r)^2*S=2*(1+r) := by
    dsimp [S]
    linear_combination c+T
  have AS : (1+r)*S=2 := by
    apply mul_left_cancel₀ hn
    linear_combination A
  have B : t^2*S=2*(1-r) := by
    rw [show t^2=(1-r)*(1+r) by linear_combination c,mul_assoc,AS,mul_comm]
  obtain ⟨z,hz⟩ := half.exists_sq
  change S=z^2 at hz
  constructor
  · apply (isSquare_iff_exists_sq _).mpr
    exact ⟨(1+r)*z, by rw [mul_pow,←hz,A]⟩
  · apply (isSquare_iff_exists_sq _).mpr
    exact ⟨t*z, by rw [mul_pow,←hz,B]⟩

private theorem reduce_tests {p : ℕ} [Fact p.Prime] {r : ℚ}
    (hd : (r.den:ZMod p)≠0)
    (hq : IsSquare (quartic r)) (hp : IsSquare (2*(1+r)))
    (hm : IsSquare (2*(1-r))) :
    SquareTests ((r.num:ZMod p)/(r.den:ZMod p)) := by
  let n := r.num
  let d : ℤ := r.den
  let ρ := (n:ZMod p)/(d:ZMod p)
  have dn : (d:ZMod p)≠0 := by simpa [d] using hd
  have dq : (d:ℚ)≠0 := by
    dsimp [d]
    push_cast
    exact_mod_cast r.den_ne_zero
  have R : (n:ℚ)/(d:ℚ)=r := by simpa [n,d] using r.num_div_den
  rw [←R] at hq hp hm
  have Q : IsSquare ((quarticForm n d:ℤ)/((d^4:ℤ):ℚ)) := by
    convert hq using 1
    unfold quarticForm quartic
    push_cast
    field_simp [dq]
  have P : IsSquare (((2*(d+n):ℤ):ℚ)/(d:ℚ)) := by
    convert hp using 1
    push_cast
    field_simp [dq]
  have M : IsSquare (((2*(d-n):ℤ):ℚ)/(d:ℚ)) := by
    convert hm using 1
    push_cast
    field_simp [dq]
  have Qbar := square_of_fraction_mod (p:=p) (d:=d^4) (by simpa using pow_ne_zero 4 dn) Q
  have Pbar := square_of_fraction_mod dn P
  have Mbar := square_of_fraction_mod dn M
  have eqρ : (r.num:ZMod p)/(r.den:ZMod p)=ρ := by simp [ρ,n,d]
  rw [eqρ]
  refine ⟨?_,?_,?_⟩
  · convert Qbar using 1
    unfold quarticForm ρ
    push_cast
    field_simp [dn]
  · convert Pbar using 1
    dsimp [ρ]
    push_cast
    field_simp [dn]
  · convert Mbar using 1
    dsimp [ρ]
    push_cast
    field_simp [dn]

private theorem cubic_roots_mod {p : ℕ} [Fact p.Prime] {n d : ℤ}
    (hd : (d:ZMod p)≠0)
    (H : (p:ℤ)^4∣mixedLeftCubic n d*mixedRightCubic n d) :
    let r := (n:ZMod p)/(d:ZMod p)
    mixedLeftCubic r 1=0 ∨ mixedRightCubic r 1=0 := by
  let a := (n:ZMod p)
  let b := (d:ZMod p)
  let r := a/b
  have b0 : b≠0 := hd
  have pp : (p:ℤ)∣mixedLeftCubic n d*mixedRightCubic n d :=
    (dvd_pow_self _ (by decide : 4≠0)).trans H
  have E := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr pp
  have EK : (↑(mixedLeftCubic n d):ZMod p)=mixedLeftCubic a b := by
    simp [mixedLeftCubic,a,b]
  have EL : (↑(mixedRightCubic n d):ZMod p)=mixedRightCubic a b := by
    simp [mixedRightCubic,a,b]
  rw [Int.cast_mul,EK,EL] at E
  have K : mixedLeftCubic a b=b^3*mixedLeftCubic r 1 := by
    unfold mixedLeftCubic r
    field_simp [b0]
  have L : mixedRightCubic a b=b^3*mixedRightCubic r 1 := by
    unfold mixedRightCubic r
    field_simp [b0]
  rw [K,L] at E
  rcases mul_eq_zero.mp E with E|E
  · exact Or.inl ((mul_eq_zero.mp E).resolve_left (pow_ne_zero 3 hd))
  · exact Or.inr ((mul_eq_zero.mp E).resolve_left (pow_ne_zero 3 hd))

/-- The resultant and all three square tests on the reduction of the
same positive mixed certificate. Only the denominator of its real part
is required to be a unit at the prime. -/
theorem mixed_pair_filter {e : ℕ} (he : e≠0) {a b : ℤ}
    (P : PairData ((a:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)
      ((b:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2-(b:ℚ)/(e:ℚ)^2))
    (pos : P.s=2*P.r^2-1) (square : IsSquare (quartic P.r))
    (half : IsSquare (1+(P.t/(1+P.r))^2))
    {p : ℕ} (hp : p.Prime) (po : p≠2) (pe : p∣e)
    (ha : ¬(p:ℤ)∣a) (hb : ¬(p:ℤ)∣b) (hs : ¬(p:ℤ)∣a+b) :
    ¬p∣P.r.den ∧ Allowed (residue hp P.r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,H⟩ := mixed_full_prime_resultant he P pos hp po pe ha hb hs
  have hd : (P.r.den:ZMod p)≠0 := fun h =>
    D ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have sq := half_squares ⟨P.rne,P.tne,P.circle⟩ half
  refine ⟨D,?_,reduce_tests hd square sq.1 sq.2⟩
  have d0 : (((P.r.den:ℤ):ZMod p))≠0 := by simpa using hd
  simpa [residue] using cubic_roots_mod d0 H

/-- Apply the sieve using the two actual words of the doubled pair. -/
theorem physical_full_prime_filter {e : ℕ} (he : 0<e) {a b : ℤ}
    (P : PairData ((a:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)
      ((b:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2-(b:ℚ)/(e:ℚ)^2))
    (pos : P.s=2*P.r^2-1) (square : IsSquare (quartic P.r))
    {w z : GaussianInt} (wn : w.norm.natAbs=e^2) (zn : z.norm.natAbs=e^2)
    (wa : |offset w|=|a|) (zs : |offset z|=|a+b|)
    {p : ℕ} (hp : p.Prime) (po : p≠2) (pe : p∣e)
    (ha : ¬(p:ℤ)∣a) (hb : ¬(p:ℤ)∣b) (hs : ¬(p:ℤ)∣a+b) :
    ¬p∣P.r.den ∧ Allowed (residue hp P.r) := by
  apply mixed_pair_filter he.ne' P pos square _ hp po pe ha hb hs
  apply word_pair_tangent_square he wn zn _ _ ⟨P.rne,P.tne,P.circle⟩ P.high
  · simp only [abs_div,←Int.cast_abs,wa]
  · rw [← add_div,← Int.cast_add]
    simp only [abs_div,←Int.cast_abs,zs]

/-- The tangent parameter itself has no pole on a surviving residue,
although the three square tests use only the reduction of the real part. -/
theorem tangent_den_not_dvd {p : ℕ} (hp : p.Prime) {r t : ℚ}
    (circ : r^2+t^2=1) (hd : ¬p∣r.den) (ok : Allowed (residue hp r)) :
    ¬p∣(t/(1+r)).den := by
  let _ : Fact p.Prime := ⟨hp⟩
  let n := r.num
  let d : ℤ := r.den
  have dn : (d:ZMod p)≠0 := by
    simpa [d,ZMod.natCast_eq_zero_iff] using hd
  have eqρ : residue hp r=(n:ZMod p)/(d:ZMod p) := by
    simp [residue,n,d]
  have rv : residue hp r≠ -1 := by
    intro h
    have K : mixedLeftCubic (-1:ZMod p) 1= -1 := by unfold mixedLeftCubic; ring
    have L : mixedRightCubic (-1:ZMod p) 1= -1 := by unfold mixedRightCubic; ring
    rcases ok.1 with H|H <;> simp only [h,K,L,neg_eq_zero,one_ne_zero] at H
  have sumbar : ((d+n:ℤ):ZMod p)≠0 := by
    intro hz
    apply rv
    rw [eqρ]
    apply (div_eq_iff dn).mpr
    push_cast at hz
    linear_combination hz
  have dq : (d:ℚ)≠0 := by
    dsimp [d]
    push_cast
    exact_mod_cast r.den_ne_zero
  have sumq : ((d+n:ℤ):ℚ)≠0 := by
    exact_mod_cast (show d+n≠0 from fun z => sumbar (by simp [z]))
  have rn : (n:ℚ)/(d:ℚ)=r := by simpa [n,d] using r.num_div_den
  have rp : (d:ℚ)*r=(n:ℚ) := by
    rw [←rn,mul_comm (d:ℚ)]
    exact div_mul_cancel₀ _ dq
  have plus : 1+r≠0 := by
    intro E
    apply sumq
    push_cast
    linear_combination (d:ℚ)*E-rp
  have U : ((d-n:ℤ):ℚ)/((d+n:ℤ):ℚ)=(t/(1+r))^2 := by
    rw [div_pow]
    apply (div_eq_div_iff sumq (pow_ne_zero 2 plus)).mpr
    push_cast
    rw [←rp]
    linear_combination -(d:ℚ)*(1+r)*circ
  exact fun H => (fraction_root_mod sumbar U).1 ((ZMod.natCast_eq_zero_iff _ _).mpr H)

#print axioms mixed_pair_filter
#print axioms physical_full_prime_filter
#print axioms tangent_den_not_dvd

end MagicSquareCenter.MixedFullPrimeSieve
