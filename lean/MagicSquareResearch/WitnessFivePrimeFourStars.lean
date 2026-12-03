import MagicSquareResearch.WitnessFivePrimeThreeStars

/-! Four balanced columns at five split primes. The flips select the
orientation at the second corner and at the second edge. -/
namespace MagicSquareCenter.Witness.FivePrimeFourStars

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant errors determinant_needed)

abbrev Row := FivePrimeThreeStars.Row

private def conjRow (a : Row) : Row :=
  ⟨star a.z,a.n,a.prime,a.odd,(normZ_star _).trans a.norm⟩

private theorem units_for (a b : Row) (ne : a.n≠b.n) (f : G →+* ZMod (a.n^2)) :
    IsUnit (f b.z) ∧ IsUnit (f (star b.z)) := norm_units a.prime b.prime ne b.norm f

def raw (flip extra lastR : Bool) (P Q R S T : G) : Fin 4 → G :=
  ![P*star P*Q^2*R^2*S^2*T^2, P^2*(Q*star Q)*(if flip then star R else R)^2*S^2*T^2,
    P^2*Q^2*(R*star R)*S^2*T^2, (if extra then star P else P)^2*Q^2*(if lastR then star R else R)^2*(S*star S)*T^2]

def projectionSign : Fin 4 → Bool := ![true,true,true,false]

def projected (flip extra lastR : Bool) (P Q R S T : G) (j : Fin 4) :=
  (signedG (projectionSign j) ((raw flip extra lastR P Q R S T j)^2)).im

def Aligned (flip extra lastR : Bool) (P Q R S T : Row) (a b : ℤ) : Prop :=
  ∀ j, projected flip extra lastR P.z Q.z R.z S.z T.z j=directions a b j

private theorem diff_layout {flip extra lastR : Bool} {P Q R S T : Row} {a b : ℤ}
    (h : Aligned flip extra lastR P Q R S T a b) {M : Type*} [CommRing M] (f : G →+* M) :
    diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 2)=
      diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 0)+diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 1) ∧
    -diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 3)=
      diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 0)-diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 1) := by
  have ha : offset (raw flip extra lastR P.z Q.z R.z S.z T.z 0)=a := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 0
  have hb : offset (raw flip extra lastR P.z Q.z R.z S.z T.z 1)=b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 1
  have hc : offset (raw flip extra lastR P.z Q.z R.z S.z T.z 2)=a+b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 2
  have hd : -offset (raw flip extra lastR P.z Q.z R.z S.z T.z 3)=a-b := by
    simpa [projected,projectionSign,signedG,offset,directions,Zsqrtd.im_neg] using h 3
  constructor
  · simp only [diff_eq,ha,hb,hc,Int.cast_add,mul_add]
  · simp only [diff_eq,ha,hb,←mul_neg,←Int.cast_neg,hd,Int.cast_sub,mul_sub]

private theorem isUnit_two (a : Row) : IsUnit (2 : ZMod (a.n^2)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow a.prime (d:=2) (by decide) (a:=2)).2
  intro h
  have := Nat.le_of_dvd (by decide : 0<2) h
  have := a.prime.two_le
  have := a.odd
  omega

private theorem imag_divides (a : Row) (f : G →+* ZMod (a.n^2)) (w : G)
    (h : f w=f (star w)) : (↑(a.n^2):ℤ) ∣ w.im := by
  let I : G := ⟨0,1⟩
  have II : I * (-I) = 1 := by decide
  have fi : IsUnit (f I) := IsUnit.of_mul_eq_one (f (-I))
    (by simpa only [map_mul,map_one] using congrArg f II)
  have e : w-star w=(2:G)*I*(w.im:ℤ) := by
    ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  have eq := congrArg f e
  simp only [map_sub,map_mul,map_ofNat,map_intCast,h,sub_self] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    (((isUnit_two a).mul fi).mul_right_inj.mp (by simpa using eq.symm))

private theorem real_divides (a : Row) (f : G →+* ZMod (a.n^2)) (w : G)
    (h : f w= -f (star w)) : (↑(a.n^2):ℤ) ∣ w.re := by
  have e : w+star w=(2:G)*(w.re:ℤ) := by
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  have eq := congrArg f e
  simp only [map_add,map_mul,map_ofNat,map_intCast,h,neg_add_cancel] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((isUnit_two a).mul_right_inj.mp (by simpa using eq.symm))

/-- The first balanced corner fixes one coordinate of Q times an
orientation of R modulo p². -/
theorem first_corner {flip extra lastR : Bool} {P Q R S T : Row} {a b : ℤ}
    (pq : P.n≠Q.n) (pr : P.n≠R.n) (ps : P.n≠S.n) (pt : P.n≠T.n)
    (h : Aligned flip extra lastR P Q R S T a b) :
    (↑(P.n^2):ℤ) ∣ ((Q.z*(if flip then R.z else star R.z))^2).im := by
  obtain ⟨⟨f,kill,uP⟩⟩ := component P.prime P.odd P.norm
  have kill4 : f P.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 0)=0 := by
    change diff f (P.z*star P.z*Q.z^2*R.z^2*S.z^2*T.z^2)=0
    simp [diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).1
  rw [Z,zero_add] at L
  let D := if flip then R.z else star R.z
  have uD : IsUnit (f D) := by
    cases flip
    · exact (units_for P R pr f).2
    · exact (units_for P R pr f).1
  let K := f (star P.z)^4*f (star S.z)^4*f (star T.z)^4*f (star Q.z)^2*f D^2
  have uK : IsUnit K :=
    ((((uP.pow 4).mul ((units_for P S ps f).2.pow 4)).mul
      ((units_for P T pt f).2.pow 4)).mul ((units_for P Q pq f).2.pow 2)).mul (uD.pow 2)
  have B1 : diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 1)= -(f ((Q.z*D)^2)*K) := by
    cases flip <;>
      simp [raw,D,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have C2 : diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 2)= -(f (star ((Q.z*D)^2))*K) := by
    cases flip <;>
      simp [raw,D,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [B1,C2] at L
  exact imag_divides P f _ (uK.mul_left_inj.mp (neg_inj.mp L)).symm

/-- The second balanced corner enforces the complementary phase
congruence, for either profile. -/
theorem second_corner {flip extra lastR : Bool} {P Q R S T : Row} {a b : ℤ}
    (qp : Q.n≠P.n) (qr : Q.n≠R.n) (qs : Q.n≠S.n) (qt : Q.n≠T.n)
    (h : Aligned flip extra lastR P Q R S T a b) :
    (↑(Q.n^2):ℤ) ∣ ((R.z*star P.z)^2).im := by
  obtain ⟨⟨f,kill,uQ⟩⟩ := component Q.prime Q.odd Q.norm
  have kill4 : f Q.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 1)=0 := by
    cases flip <;> simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).1
  rw [Z,add_zero] at L
  let K := f (star Q.z)^4*f (star S.z)^4*f (star T.z)^4*f (star P.z)^2*f (star R.z)^2
  have uK : IsUnit K :=
    ((((uQ.pow 4).mul ((units_for Q S qs f).2.pow 4)).mul
      ((units_for Q T qt f).2.pow 4)).mul ((units_for Q P qp f).2.pow 2)).mul
      ((units_for Q R qr f).2.pow 2)
  have A0 : diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 0)= -(f (star ((R.z*star P.z)^2))*K) := by
    simp [raw,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have C2 : diff f (raw flip extra lastR P.z Q.z R.z S.z T.z 2)= -(f ((R.z*star P.z)^2)*K) := by
    simp [raw,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [A0,C2] at L
  exact imag_divides Q f _ (uK.mul_left_inj.mp (neg_inj.mp L))

/-- Without flipping R at the second corner, the balanced edge imposes
a third congruence, now on the real part. -/
theorem unflipped_edge {extra lastR : Bool} {P Q R S T : Row} {a b : ℤ}
    (rp : R.n≠P.n) (rq : R.n≠Q.n) (rs : R.n≠S.n) (rt : R.n≠T.n)
    (h : Aligned false extra lastR P Q R S T a b) :
    (↑(R.n^2):ℤ) ∣ ((Q.z*star P.z)^2).re := by
  obtain ⟨⟨f,kill,uR⟩⟩ := component R.prime R.odd R.norm
  have kill4 : f R.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw false extra lastR P.z Q.z R.z S.z T.z 2)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).1
  rw [Z] at L
  let K := f (star R.z)^4*f (star S.z)^4*f (star T.z)^4*f (star P.z)^2*f (star Q.z)^2
  have uK : IsUnit K :=
    ((((uR.pow 4).mul ((units_for R S rs f).2.pow 4)).mul
      ((units_for R T rt f).2.pow 4)).mul ((units_for R P rp f).2.pow 2)).mul
      ((units_for R Q rq f).2.pow 2)
  have A0 : diff f (raw false extra lastR P.z Q.z R.z S.z T.z 0)= -(f (star ((Q.z*star P.z)^2))*K) := by
    simp [raw,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have B1 : diff f (raw false extra lastR P.z Q.z R.z S.z T.z 1)= -(f ((Q.z*star P.z)^2)*K) := by
    simp [raw,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [A0,B1] at L
  apply real_divides R f _
  apply uK.mul_left_inj.mp
  linear_combination L

private theorem coordinate_limits (A B : Row) (ne : A.n≠B.n) :
    let w := (A.z*B.z)^2
    (w.re≠0 ∧ |w.re|<(A.n:ℤ)*B.n) ∧ (w.im≠0 ∧ |w.im|<(A.n:ℤ)*B.n) := by
  let z := A.z*B.z
  have PA : EFEComposite.Primitive A.z := by
    simpa using FullPrime.primitive_gaussian_power A.prime A.odd A.norm 1
  have PB : EFEComposite.Primitive B.z := by
    simpa using FullPrime.primitive_gaussian_power B.prime B.odd B.norm 1
  have prim : EFEComposite.Primitive z := EFEComposite.primitive_mul PA PB
    (by simpa only [A.norm,B.norm,Int.natAbs_natCast] using (Nat.coprime_primes A.prime B.prime).mpr ne)
  have N : normZ z=(A.n:ℤ)*B.n := by rw [show z=A.z*B.z from rfl,normZ_mul,A.norm,B.norm]
  have a2 : (2:ℤ)≤A.n := by exact_mod_cast A.prime.two_le
  have b2 : (2:ℤ)≤B.n := by exact_mod_cast B.prime.two_le
  have pos : 0≤(A.n:ℤ)*B.n := by positivity
  have od : Odd (normZ z) := by
    rw [N]
    exact (by exact_mod_cast Nat.odd_iff.mpr A.odd : Odd (A.n:ℤ)).mul
      (by exact_mod_cast Nat.odd_iff.mpr B.odd : Odd (B.n:ℤ))
  obtain ⟨re,im⟩ := EFEComposite.pow_off_axes prim od (by rw [N]; nlinarith) (by decide : 0<2)
  have E : (z^2).re^2+(z^2).im^2=((A.n:ℤ)*B.n)^2 := by
    change normZ (z^2)=_
    rw [normZ_pow,N]
  change ((z^2).re≠0 ∧ |(z^2).re|<_) ∧ ((z^2).im≠0 ∧ |(z^2).im|<_)
  refine ⟨⟨re,?_⟩,⟨im,?_⟩⟩
  · apply (sq_lt_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]
    nlinarith [sq_pos_of_ne_zero im]
  · apply (sq_lt_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]
    nlinarith [sq_pos_of_ne_zero re]

private theorem strict_bound {m x n : ℤ} (ne : x≠0) (large : |x|<n) (D : m∣x) : m<n :=
  lt_of_le_of_lt (Int.le_of_dvd (abs_pos.mpr ne) (by rwa [dvd_abs])) large

/-- The three constraints cycle through the prime products in the
unflipped profile, giving a contradiction with no height bounds. -/
theorem unflipped_impossible {extra lastR : Bool} {P Q R S T : Row} {a b : ℤ}
    (pq : P.n≠Q.n) (pr : P.n≠R.n) (qr : Q.n≠R.n)
    (ps : P.n≠S.n) (pt : P.n≠T.n) (qs : Q.n≠S.n) (qt : Q.n≠T.n)
    (rs : R.n≠S.n) (rt : R.n≠T.n)
    (h : Aligned false extra lastR P Q R S T a b) : False := by
  have dp := first_corner pq pr ps pt h
  have dq := second_corner pq.symm qr qs qt h
  have dr := unflipped_edge pr.symm qr.symm rs rt h
  have lp := (coordinate_limits Q (conjRow R) qr).2
  have lq := (coordinate_limits R (conjRow P) pr.symm).2
  have lr := (coordinate_limits Q (conjRow P) pq.symm).1
  have P2 : (P.n:ℤ)^2<(Q.n:ℤ)*R.n := by
    simpa only [conjRow,if_false,Nat.cast_pow] using strict_bound lp.1 lp.2 dp
  have Q2 : (Q.n:ℤ)^2<(R.n:ℤ)*P.n := by
    simpa only [conjRow,Nat.cast_pow] using strict_bound lq.1 lq.2 dq
  have R2 : (R.n:ℤ)^2<(Q.n:ℤ)*P.n := by
    simpa only [conjRow,Nat.cast_pow] using strict_bound lr.1 lr.2 dr
  have hp : (0:ℤ)<P.n := by exact_mod_cast P.prime.pos
  have hq : (0:ℤ)<Q.n := by exact_mod_cast Q.prime.pos
  have hr : (0:ℤ)<R.n := by exact_mod_cast R.prime.pos
  have B : (P.n:ℤ)^2*(Q.n:ℤ)^2<((Q.n:ℤ)*R.n)*((R.n:ℤ)*P.n) :=
    (mul_lt_mul_of_pos_right P2 (by positivity)).trans (mul_lt_mul_of_pos_left Q2 (by positivity))
  have C : (P.n:ℤ)^2*(Q.n:ℤ)^2*(R.n:ℤ)^2 <
      ((Q.n:ℤ)*R.n)*((R.n:ℤ)*P.n)*((Q.n:ℤ)*P.n) :=
    (mul_lt_mul_of_pos_right B (by positivity)).trans (mul_lt_mul_of_pos_left R2 (by positivity))
  exact (lt_irrefl _) ((show ((Q.n:ℤ)*R.n)*((R.n:ℤ)*P.n)*((Q.n:ℤ)*P.n)=
    (P.n:ℤ)^2*(Q.n:ℤ)^2*(R.n:ℤ)^2 by ring) ▸ C)



/-- The other corner comparison uses the second physical equation. -/
theorem corner_diagonal {flip extra : Bool} {P Q R S T : Row} {a b : ℤ}
    (qp : Q.n≠P.n) (qr : Q.n≠R.n) (qs : Q.n≠S.n) (qt : Q.n≠T.n)
    (h : Aligned flip extra false P Q R S T a b) :
    (↑(Q.n^2):ℤ) ∣ ((S.z*(if extra then P.z else star P.z))^2).re := by
  obtain ⟨⟨f,kill,uQ⟩⟩ := component Q.prime Q.odd Q.norm
  have kill4 : f Q.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw flip extra false P.z Q.z R.z S.z T.z 1)=0 := by
    cases flip <;> simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).2
  rw [Z,sub_zero] at L
  let D := if extra then P.z else star P.z
  have uD : IsUnit (f D) := by
    cases extra
    · exact (units_for Q P qp f).2
    · exact (units_for Q P qp f).1
  let K := f (star Q.z)^4*f (star R.z)^4*f (star T.z)^4*f D^2*f (star S.z)^2
  have uK : IsUnit K :=
    ((((uQ.pow 4).mul ((units_for Q R qr f).2.pow 4)).mul
      ((units_for Q T qt f).2.pow 4)).mul (uD.pow 2)).mul ((units_for Q S qs f).2.pow 2)
  have A0 : diff f (raw flip extra false P.z Q.z R.z S.z T.z 0)= -(f (star ((S.z*D)^2))*K) := by
    cases extra <;>
      simp [raw,D,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have B3 : diff f (raw flip extra false P.z Q.z R.z S.z T.z 3)= -(f ((S.z*D)^2)*K) := by
    cases extra <;>
      simp [raw,D,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [A0,B3] at L
  apply real_divides Q f _
  apply uK.mul_left_inj.mp
  linear_combination L

def rowTypes : Fin 5 → Fin 4 → ℤ :=
  ![![0,1,1,-1],![1,0,1,1],![1,-1,0,-1],![1,1,1,0],![1,1,1,1]]

theorem distinct_row_types : ∀ i j : Fin 5, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

/-- Subtract the last row from each of the four starred rows. -/
theorem reduced_minor : (!![-1,0,0,-2;0,-1,0,0;0,-2,-1,-2;0,0,0,-1] :
    Matrix (Fin 4) (Fin 4) ℤ).det=1 := by decide +kernel

def coefficients (lastR : Bool) (P Q R : G) : Fin 4 → G :=
  ![(P*star P)^2*Q^4*R^4,
    P^4*(Q*star Q)^2*(star R)^4,
    P^4*Q^4*(R*star R)^2,
    -((star P)^4*Q^4*(if lastR then star R else R)^4)]

def F (lastR : Bool) (P Q R : G) : G := coefficients lastR P Q R 2-coefficients lastR P Q R 0-coefficients lastR P Q R 1
def J (lastR : Bool) (P Q R : G) : G := coefficients lastR P Q R 1-coefficients lastR P Q R 0
def D (lastR : Bool) (P Q R : G) : G := coefficients lastR P Q R 3

def strip (lastR : Bool) (P Q R Z : G) (K : ℤ) : Fin 4 → G :=
  ![coefficients lastR P Q R 0*Z,coefficients lastR P Q R 1*Z,coefficients lastR P Q R 2*Z,
    (K:G)*D lastR P Q R]

def u (lastR : Bool) (P Q R : G) : ℤ := area (F lastR P Q R) (D lastR P Q R)
def v (lastR : Bool) (P Q R : G) : ℤ := area (⟨0,1⟩*F lastR P Q R) (D lastR P Q R)
def k (lastR : Bool) (P Q R : G) : ℤ := -area (F lastR P Q R) (J lastR P Q R)
def delta (lastR : Bool) (P Q R : G) : ℤ := (u lastR P Q R)^2+(v lastR P Q R)^2-(k lastR P Q R)^2

theorem determinant_formula (lastR : Bool) (P Q R Z : G) (K : ℤ) :
    determinant (strip lastR P Q R Z K) =
      K*(u lastR P Q R*Z.re+v lastR P Q R*Z.im)-normZ Z*k lastR P Q R := by
  have e1 : (errors (strip lastR P Q R Z K)).1=Z*F lastR P Q R := by
    simp [errors,strip,F]
    ring
  have e2 : (errors (strip lastR P Q R Z K)).2=(K:G)*D lastR P Q R+Z*J lastR P Q R := by
    simp [errors,strip,J]
    ring
  simp only [determinant,e1,e2,u,v,k]
  change _ = _ - (Z.re ^ 2 + Z.im ^ 2) * _
  simp [area,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add] <;> ring

private theorem scale_norm (S : G) : (normZ S : G)=S*star S := by
  change (⟨normZ S,0⟩ : G)=S*star S
  ext <;> simp [normZ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

theorem projected_word (lastR : Bool) (P Q R S T : G) (j : Fin 4) :
    projected true true lastR P Q R S T j=
      (T^4*strip lastR P Q R (S^4) (normZ S^2) j).im := by
  have N : ((normZ S^2 : ℤ):G)=(S*star S)^2 := by rw [Int.cast_pow,scale_norm]
  apply congrArg Zsqrtd.im
  cases lastR <;> fin_cases j <;>
    simp [projectionSign,signedG,raw,strip,coefficients,D,N,mul_pow,←pow_mul,star_pow] <;> ring

private theorem norm_nonzero (S : G) (hs : S≠0) : normZ S≠0 := by
  intro h
  change S.re^2+S.im^2=0 at h
  apply hs
  ext
  · change S.re=0
    by_contra hn
    nlinarith [sq_nonneg S.im,sq_pos_of_ne_zero hn]
  · change S.im=0
    by_contra hn
    nlinarith [sq_nonneg S.re,sq_pos_of_ne_zero hn]

/-- The two physical equations force a line on the unit circle of S⁴. -/
theorem circle_line {lastR : Bool} {P Q R S T : G} {a b : ℤ} (hs : S≠0) (ht : T≠0)
    (aligned : ∀ j, projected true true lastR P Q R S T j=directions a b j) :
    u lastR P Q R*(S^4).re+v lastR P Q R*(S^4).im = k lastR P Q R*(normZ S)^2 := by
  have N : normZ (S^4)=(normZ S^2)^2 := by rw [normZ_pow]; ring
  have nz : normZ S^2≠0 := pow_ne_zero 2 (norm_nonzero S hs)
  have h := determinant_needed (W:=T^4) (pow_ne_zero 4 ht)
    (fun j => (projected_word lastR P Q R S T j).symm.trans (aligned j))
  rw [determinant_formula,N] at h
  have E : (normZ S)^2*(u lastR P Q R*(S^4).re+v lastR P Q R*(S^4).im-k lastR P Q R*(normZ S)^2)=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left nz)

theorem delta_square {lastR : Bool} {P Q R S T : G} {a b : ℤ} (hs : S≠0) (ht : T≠0)
    (aligned : ∀ j, projected true true lastR P Q R S T j=directions a b j) :
    IsSquare (delta lastR P Q R) := by
  let K := (normZ S)^2
  let w := u lastR P Q R*(S^4).im-v lastR P Q R*(S^4).re
  have ln := circle_line hs ht aligned
  change u lastR P Q R*(S^4).re+v lastR P Q R*(S^4).im=k lastR P Q R*K at ln
  have n : (S^4).re^2+(S^4).im^2=K^2 := by
    change normZ (S^4)=_
    rw [normZ_pow]
    unfold K
    ring
  have E : w^2=delta lastR P Q R*K^2 := by
    unfold w delta
    linear_combination (u lastR P Q R^2+v lastR P Q R^2)*n -
      (u lastR P Q R*(S^4).re+v lastR P Q R*(S^4).im+k lastR P Q R*K)*ln
  have nz : K≠0 := pow_ne_zero 2 (norm_nonzero S hs)
  have nq : (K:ℚ)≠0 := by exact_mod_cast nz
  have ER : (w:ℚ)^2=(delta lastR P Q R:ℚ)*(K:ℚ)^2 := by exact_mod_cast E
  have sq : IsSquare (delta lastR P Q R:ℚ) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(w:ℚ)/K,?_⟩
    rw [div_pow]
    exact (eq_div_iff (pow_ne_zero 2 nq)).mpr ER.symm
  have H := (Rat.isSquare_iff.mp sq).1
  rwa [Rat.num_intCast] at H

def ctrlP : G := ⟨3,2⟩
def ctrlQ : G := ⟨-9,46⟩
def ctrlR : G := ⟨-9,-46⟩
def ctrlS : G := ⟨3,2⟩
def ctrlT : G := ⟨3,-2⟩

def ctrlB : ℤ := (projected true true true ctrlP ctrlQ ctrlR ctrlS ctrlT 1)
def ctrlGrid : Fin 3 → Fin 3 → ℤ := grid (13^18) 0 ctrlB
def ctrlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![28561,28321,28799],![28799,28561,28321],![28321,28799,28561]]

theorem control_aligned : ∀ j,
    projected true true true ctrlP ctrlQ ctrlR ctrlS ctrlT j=directions 0 ctrlB j := by
  decide +kernel

theorem control_grid :
    (∀ i j, 0<ctrlRoots i j ∧ (13^5*ctrlRoots i j)^2=ctrlGrid i j) ∧
    Lines ctrlGrid (3*13^18) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

/-- The stronger corner inequalities and the edge norm bound are
inconsistent for distinct split primes. -/
theorem no_first_flip_arithmetic {p q s : ℤ} (pq : 50<p*q)
    (hp : p^4 ≤ q*s) (hq : q^4 ≤ 2*p*s) (he : s^2 ≤ 25*(p*q)^2) : False := by
  have H := mul_le_mul hp hq (by positivity : 0≤q^4)
    (le_trans (by positivity : 0≤p^4) hp)
  have M : (p*q)^4 ≤ 2*(p*q)*s^2 := by nlinarith
  have ep : 0<2*(p*q) := by omega
  have N := M.trans (mul_le_mul_of_nonneg_left he ep.le)
  have I : (p*q)^4 ≤ (2*(p*q))*(25*(p*q)^2) := N
  have B : (p*q)^4 > (2*(p*q))*(25*(p*q)^2) := by
    have := mul_pos (show 0<p*q-50 by omega) (show 0<(p*q)^3 by positivity)
    nlinarith
  exact (not_lt_of_ge I) B

/-- Eliminate the fourth-power phase from the two equations at the
balanced first edge. -/
theorem first_edge_ratios {A : Type*} [CommRing A] {X Y U W : A}
    (unit : IsUnit X) (c : (0:A)= -X+X^2*Y*U^2*W)
    (d : -Y^2*U*W= -X-X^2*Y*U^2*W) : 2*X^2*U=Y := by
  apply unit.mul_left_inj.mp
  linear_combination -(Y-X^2*U)*c+X^2*U*d

/-- At the second edge the surviving offsets give two independent
equations in the other three phases. -/
theorem second_edge_ratios {A : Type*} [CommRing A] {X Y Z : A}
    (unit : IsUnit X) (c : Z=X+Y*Z^2) (d : X=Y*Z^2) : Z=2*X ∧ 4*X*Y=1 := by
  have E : Z=2*X := by linear_combination c-d
  refine ⟨E,unit.mul_left_inj.mp ?_⟩
  rw [E] at d
  linear_combination -d

private theorem cancel_bound {a b k : ℤ} (hk : 0<k) (h : k*a≤k*b) : a≤b := by
  by_contra! h'
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' hk)

/-- Bounds making the final orientation a finite experiment for fixed q. -/
theorem open_prime_bounds {p q r s : ℤ} (hp : 0<p) (hq : 0<q) (hs : 0<s)
    (pr : p^4≤q*r) (er : r≤3*p^2*q*s) (es : s^2≤9*p*q) :
    p^2≤3*q^2*s ∧ s^3≤243*q^4 := by
  have P : p^2≤3*q^2*s := by
    apply cancel_bound (k:=p^2) (by positivity)
    have H := pr.trans (mul_le_mul_of_nonneg_left er hq.le)
    nlinarith only [H]
  refine ⟨P, cancel_bound (k:=s) hs ?_⟩
  have S : s^4≤81*p^2*q^2 := by
    have H := mul_le_mul es es (sq_nonneg s) (by positivity : 0≤9*p*q)
    nlinarith only [H]
  have H := S.trans (show 81*p^2*q^2≤243*q^4*s by
    have E := mul_le_mul_of_nonneg_left P (by positivity : 0≤81*q^2)
    nlinarith only [E])
  nlinarith only [H]

/-- With the second-edge P flip alone the first-edge bound is too small. -/
theorem no_second_flip_arithmetic {p q r s : ℤ} (hp : 0<p) (hq : 5≤q) (hs : 0<s)
    (pr : p^4≤q*r) (qs : q^4≤2*p*s) (er : r≤3*p*s) (es : s^2≤9*p*q) :
    False := by
  have q0 : 0<q := by omega
  have P : p^3≤3*q*s := by
    apply cancel_bound hp
    have H := pr.trans (mul_le_mul_of_nonneg_left er q0.le)
    nlinarith only [H]
  have P5 : p^5≤81*q^3 := by
    apply cancel_bound hp
    have B := mul_le_mul P P (by positivity : 0≤p^3) (by positivity : 0≤3*q*s)
    have C := mul_le_mul_of_nonneg_left es (by positivity : 0≤9*q^2)
    nlinarith only [B,C]
  have Q7 : q^7≤36*p^3 := by
    apply cancel_bound q0
    have B := mul_le_mul qs qs (by positivity : 0≤q^4) (by positivity : 0≤2*p*s)
    have C := mul_le_mul_of_nonneg_left es (by positivity : 0≤4*p^2)
    nlinarith only [B,C]
  have Q35 : q^35≤36^5*p^15 := by
    have H := pow_le_pow_left₀ (by positivity : 0≤q^7) Q7 5
    nlinarith only [H]
  have P15 : p^15≤81^3*q^9 := by
    have H := pow_le_pow_left₀ (by positivity : 0≤p^5) P5 3
    nlinarith only [H]
  have Q26 : q^26≤36^5*81^3 := by
    apply cancel_bound (k:=q^9) (by positivity)
    have H := Q35.trans (mul_le_mul_of_nonneg_left P15 (by positivity : 0≤(36:ℤ)^5))
    nlinarith only [H]
  have H : (5:ℤ)^26≤q^26 := pow_le_pow_left₀ (by decide) hq 26
  have bad := H.trans Q26
  norm_num at bad

def exampleP : G := ⟨59,20⟩
def exampleQ : G := ⟨2,1⟩
def exampleR : G := ⟨6041888,-2978385⟩

theorem example_square_residues : ∀ t : Fin 19,
    (t.val : ZMod 19)^2 ≠ (delta true exampleP exampleQ exampleR : ZMod 19) := by
  decide +kernel

theorem example_excluded {S T : G} {a b : ℤ} (hs : S≠0) (ht : T≠0)
    (aligned : ∀ j, projected true true true exampleP exampleQ exampleR S T j=directions a b j) :
    False := by
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (delta_square hs ht aligned)
  let t : ZMod 19 := x
  have E : (delta true exampleP exampleQ exampleR : ZMod 19)=t^2 := by
    simpa only [t,Int.cast_pow] using congrArg (fun z : ℤ => (z:ZMod 19)) hx
  apply example_square_residues ⟨t.val,t.val_lt⟩
  simpa only [ZMod.natCast_zmod_val] using E.symm

#print axioms open_prime_bounds
#print axioms no_second_flip_arithmetic
#print axioms first_edge_ratios
#print axioms second_edge_ratios
#print axioms example_excluded
#print axioms unflipped_impossible
#print axioms corner_diagonal
#print axioms distinct_row_types
#print axioms reduced_minor
#print axioms circle_line
#print axioms delta_square
#print axioms control_aligned
#print axioms control_grid
#print axioms no_first_flip_arithmetic

end MagicSquareCenter.Witness.FivePrimeFourStars
