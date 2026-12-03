import MagicSquareResearch.WitnessFivePrimeTwoStars

/-! Three balanced columns at five split primes. The Boolean flip selects
the extreme orientation of the R row in the second corner. -/
namespace MagicSquareCenter.Witness.FivePrimeThreeStars

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant errors determinant_needed)

structure Row where
  z : G
  n : ℕ
  prime : n.Prime
  odd : n%2=1
  norm : normZ z=n

private def Row.conj (a : Row) : Row :=
  ⟨star a.z,a.n,a.prime,a.odd,(normZ_star _).trans a.norm⟩

private theorem units_for (a b : Row) (ne : a.n≠b.n) (f : G →+* ZMod (a.n^2)) :
    IsUnit (f b.z) ∧ IsUnit (f (star b.z)) := norm_units a.prime b.prime ne b.norm f

def raw (flip : Bool) (P Q R S T : G) : Fin 4 → G :=
  ![P*star P*Q^2*R^2*S^2*T^2, P^2*(Q*star Q)*(if flip then star R else R)^2*S^2*T^2,
    P^2*Q^2*(R*star R)*S^2*T^2, P^2*Q^2*R^2*(star S)^2*T^2]

def projectionSign : Fin 4 → Bool := ![true,true,true,false]

def projected (flip : Bool) (P Q R S T : G) (j : Fin 4) :=
  (signedG (projectionSign j) ((raw flip P Q R S T j)^2)).im

def Aligned (flip : Bool) (P Q R S T : Row) (a b : ℤ) : Prop :=
  ∀ j, projected flip P.z Q.z R.z S.z T.z j=directions a b j

private theorem diff_layout {flip : Bool} {P Q R S T : Row} {a b : ℤ}
    (h : Aligned flip P Q R S T a b) {M : Type*} [CommRing M] (f : G →+* M) :
    diff f (raw flip P.z Q.z R.z S.z T.z 2)=
      diff f (raw flip P.z Q.z R.z S.z T.z 0)+diff f (raw flip P.z Q.z R.z S.z T.z 1) ∧
    -diff f (raw flip P.z Q.z R.z S.z T.z 3)=
      diff f (raw flip P.z Q.z R.z S.z T.z 0)-diff f (raw flip P.z Q.z R.z S.z T.z 1) := by
  have ha : offset (raw flip P.z Q.z R.z S.z T.z 0)=a := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 0
  have hb : offset (raw flip P.z Q.z R.z S.z T.z 1)=b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 1
  have hc : offset (raw flip P.z Q.z R.z S.z T.z 2)=a+b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 2
  have hd : -offset (raw flip P.z Q.z R.z S.z T.z 3)=a-b := by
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
theorem first_corner {flip : Bool} {P Q R S T : Row} {a b : ℤ}
    (pq : P.n≠Q.n) (pr : P.n≠R.n) (ps : P.n≠S.n) (pt : P.n≠T.n)
    (h : Aligned flip P Q R S T a b) :
    (↑(P.n^2):ℤ) ∣ ((Q.z*(if flip then R.z else star R.z))^2).im := by
  obtain ⟨⟨f,kill,uP⟩⟩ := component P.prime P.odd P.norm
  have kill4 : f P.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw flip P.z Q.z R.z S.z T.z 0)=0 := by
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
  have B1 : diff f (raw flip P.z Q.z R.z S.z T.z 1)= -(f ((Q.z*D)^2)*K) := by
    cases flip <;>
      simp [raw,D,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have C2 : diff f (raw flip P.z Q.z R.z S.z T.z 2)= -(f (star ((Q.z*D)^2))*K) := by
    cases flip <;>
      simp [raw,D,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [B1,C2] at L
  exact imag_divides P f _ (uK.mul_left_inj.mp (neg_inj.mp L)).symm

/-- The second balanced corner enforces the complementary phase
congruence, for either profile. -/
theorem second_corner {flip : Bool} {P Q R S T : Row} {a b : ℤ}
    (qp : Q.n≠P.n) (qr : Q.n≠R.n) (qs : Q.n≠S.n) (qt : Q.n≠T.n)
    (h : Aligned flip P Q R S T a b) :
    (↑(Q.n^2):ℤ) ∣ ((R.z*star P.z)^2).im := by
  obtain ⟨⟨f,kill,uQ⟩⟩ := component Q.prime Q.odd Q.norm
  have kill4 : f Q.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw flip P.z Q.z R.z S.z T.z 1)=0 := by
    cases flip <;> simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).1
  rw [Z,add_zero] at L
  let K := f (star Q.z)^4*f (star S.z)^4*f (star T.z)^4*f (star P.z)^2*f (star R.z)^2
  have uK : IsUnit K :=
    ((((uQ.pow 4).mul ((units_for Q S qs f).2.pow 4)).mul
      ((units_for Q T qt f).2.pow 4)).mul ((units_for Q P qp f).2.pow 2)).mul
      ((units_for Q R qr f).2.pow 2)
  have A0 : diff f (raw flip P.z Q.z R.z S.z T.z 0)= -(f (star ((R.z*star P.z)^2))*K) := by
    simp [raw,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have C2 : diff f (raw flip P.z Q.z R.z S.z T.z 2)= -(f ((R.z*star P.z)^2)*K) := by
    simp [raw,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [A0,C2] at L
  exact imag_divides Q f _ (uK.mul_left_inj.mp (neg_inj.mp L))

/-- Without flipping R at the second corner, the balanced edge imposes
a third congruence, now on the real part. -/
theorem unflipped_edge {P Q R S T : Row} {a b : ℤ}
    (rp : R.n≠P.n) (rq : R.n≠Q.n) (rs : R.n≠S.n) (rt : R.n≠T.n)
    (h : Aligned false P Q R S T a b) :
    (↑(R.n^2):ℤ) ∣ ((Q.z*star P.z)^2).re := by
  obtain ⟨⟨f,kill,uR⟩⟩ := component R.prime R.odd R.norm
  have kill4 : f R.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw false P.z Q.z R.z S.z T.z 2)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).1
  rw [Z] at L
  let K := f (star R.z)^4*f (star S.z)^4*f (star T.z)^4*f (star P.z)^2*f (star Q.z)^2
  have uK : IsUnit K :=
    ((((uR.pow 4).mul ((units_for R S rs f).2.pow 4)).mul
      ((units_for R T rt f).2.pow 4)).mul ((units_for R P rp f).2.pow 2)).mul
      ((units_for R Q rq f).2.pow 2)
  have A0 : diff f (raw false P.z Q.z R.z S.z T.z 0)= -(f (star ((Q.z*star P.z)^2))*K) := by
    simp [raw,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have B1 : diff f (raw false P.z Q.z R.z S.z T.z 1)= -(f ((Q.z*star P.z)^2)*K) := by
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
theorem unflipped_impossible {P Q R S T : Row} {a b : ℤ}
    (pq : P.n≠Q.n) (pr : P.n≠R.n) (qr : Q.n≠R.n)
    (ps : P.n≠S.n) (pt : P.n≠T.n) (qs : Q.n≠S.n) (qt : Q.n≠T.n)
    (rs : R.n≠S.n) (rt : R.n≠T.n)
    (h : Aligned false P Q R S T a b) : False := by
  have dp := first_corner pq pr ps pt h
  have dq := second_corner pq.symm qr qs qt h
  have dr := unflipped_edge pr.symm qr.symm rs rt h
  have lp := (coordinate_limits Q R.conj qr).2
  have lq := (coordinate_limits R P.conj pr.symm).2
  have lr := (coordinate_limits Q P.conj pq.symm).1
  have P2 : (P.n:ℤ)^2<(Q.n:ℤ)*R.n := by
    simpa only [Row.conj,if_false,Nat.cast_pow] using strict_bound lp.1 lp.2 dp
  have Q2 : (Q.n:ℤ)^2<(R.n:ℤ)*P.n := by
    simpa only [Row.conj,Nat.cast_pow] using strict_bound lq.1 lq.2 dq
  have R2 : (R.n:ℤ)^2<(Q.n:ℤ)*P.n := by
    simpa only [Row.conj,Nat.cast_pow] using strict_bound lr.1 lr.2 dr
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


/-- Each squared imaginary congruence in the open profile gives an
exact union of two Gaussian coordinate lines. -/
theorem inverse_coordinate {p : ℕ} (hp : p.Prime) (op : p%2=1)
    {z : G} (prim : EFEComposite.Primitive z) :
    (p:ℤ)^2 ∣ (z^2).im ↔ (p:ℤ)^2 ∣ z.re ∨ (p:ℤ)^2 ∣ z.im := by
  have E : (z^2).im=2*(z.re*z.im) := by
    simp [pow_two,Zsqrtd.im_mul] <;> ring
  have h2 : ¬(p:ℤ) ∣ 2 := by
    intro h
    have H := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    have P : (2:ℤ)≤p := by exact_mod_cast hp.two_le
    have eq : p=2 := by omega
    omega
  have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [E]
  constructor
  · intro H
    have D := prime.pow_dvd_of_dvd_mul_left 2 h2 H
    by_cases h : (p:ℤ) ∣ z.re
    · have h' : ¬(p:ℤ) ∣ z.im := by
        intro h'
        have e : p∣1 := by
          rw [←prim.gcd_eq_one]
          exact Nat.dvd_gcd (Int.natCast_dvd.mp h) (Int.natCast_dvd.mp h')
        exact hp.ne_one (Nat.dvd_one.mp e)
      exact Or.inl (prime.pow_dvd_of_dvd_mul_right 2 h' D)
    · exact Or.inr (prime.pow_dvd_of_dvd_mul_left 2 h D)
  · rintro (a|a)
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left a _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right a _) _


/-- For P=2+i and q=41, the entire normalized R chart up to
real coordinate 512 is excluded by the q² inverse line alone. -/
theorem excluded_small_41 {P Q R S T : Row} {a b : ℤ}
    (gen : P.z=⟨2,1⟩) (p5 : P.n=5) (q41 : Q.n=41)
    (rp : R.n≠P.n) (qr : Q.n≠R.n) (qs : Q.n≠S.n) (qt : Q.n≠T.n)
    (pos : 2≤R.z.re) (bound : R.z.re≤512) (chart : |R.z.im|<R.z.re)
    (aligned : Aligned true P Q R S T a b) : False := by
  let z := R.z*star P.z
  have H := second_corner (by rw [p5,q41]; decide) qr qs qt aligned
  have d : (41:ℤ)^2 ∣ (z^2).im := by simpa only [z,q41,Nat.cast_ofNat,Nat.cast_pow] using H
  have prim : EFEComposite.Primitive z :=
    (FivePrimeGrouped.primitive_grouped R.prime P.prime R.odd P.odd rp
      R.norm ((normZ_star _).trans P.norm)).1
  have co := (inverse_coordinate (by decide : Nat.Prime 41) (by decide) prim).mp d
  have X : z.re=2*R.z.re+R.z.im := by
    rw [show z=R.z*star P.z from rfl,gen]
    norm_num [Zsqrtd.re_mul]
    ring
  have Y : z.im=2*R.z.im-R.z.re := by
    rw [show z=R.z*star P.z from rfl,gen]
    norm_num [Zsqrtd.im_mul]
    ring
  have L := abs_lt.mp chart
  have zero {w : ℤ} (lo : -1681<w) (hi : w<1681) (dv : (41:ℤ)^2∣w) : w=0 := by
    obtain ⟨k,h⟩ := dv
    norm_num at h
    omega
  have impossible := (coordinate_limits R P.conj rp).2.1
  apply impossible
  change (z^2).im=0
  rcases co with H|H
  · have eq := zero (by rw [X]; omega) (by rw [X]; omega) H
    simp [pow_two,Zsqrtd.im_mul,eq]
  · have eq := zero (by rw [Y]; omega) (by rw [Y]; omega) H
    simp [pow_two,Zsqrtd.im_mul,eq]

def rowTypes : Fin 5 → Fin 4 → ℤ :=
  ![![0,1,1,1],![1,0,1,1],![1,-1,0,1],![1,1,1,-1],![1,1,1,1]]

theorem distinct_row_types : ∀ i j : Fin 5, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

theorem reduced_minor : (!![-1,0,0;-2,-1,0;0,0,-2] : Matrix (Fin 3) (Fin 3) ℤ).det= -2 := by
  norm_num [Matrix.det_fin_three] <;> decide +kernel

def strip (P Q R Z : G) : Fin 4 → G :=
  ![(P*star P)^2*Q^4*R^4*Z,
    P^4*(Q*star Q)^2*(star R)^4*Z,
    P^4*Q^4*(R*star R)^2*Z,
    -(P^4*Q^4*R^4*star Z)]

theorem projected_word (P Q R S T : G) (j : Fin 4) :
    projected true P Q R S T j=(T^4*strip P Q R (S^4) j).im := by
  apply congrArg Zsqrtd.im
  fin_cases j <;> simp [raw,strip,projectionSign,signedG,mul_pow,←pow_mul,star_pow] <;> ring

def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![24134045,27389999,20363993],
    ![20363993,24134045,27389999],
    ![27389999,20363993,24134045]]

def controlB : ℤ := (((⟨2,1⟩:G)^4)*(⟨3,2⟩:G)^8*(⟨3,-2⟩:G)^16).im
def controlGrid : Fin 3 → Fin 3 → ℤ := grid ((5*13^6)^2) 0 controlB

theorem control_aligned : ∀ j, projected true ⟨2,1⟩ ⟨5,-12⟩ ⟨5,12⟩ ⟨3,2⟩ ⟨3,-2⟩ j=
    directions 0 controlB j := by decide +kernel

theorem control_grid :
    (∀ i j, 0<controlRoots i j ∧ (controlRoots i j)^2=controlGrid i j) ∧
    Lines controlGrid (3*(5*13^6)^2) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _
private theorem strip_linear (P Q R Z : G) :
    strip P Q R Z=fun j => (Z.re:G)*strip P Q R 1 j+(Z.im:G)*strip P Q R ⟨0,1⟩ j := by
  funext j
  fin_cases j <;> ext <;>
    simp [strip,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add] <;> ring

def A (P Q R : G) : ℤ := area (errors (strip P Q R 1)).1 (errors (strip P Q R 1)).2

def B (P Q R : G) : ℤ :=
  area (errors (strip P Q R 1)).1 (errors (strip P Q R ⟨0,1⟩)).2 +
    area (errors (strip P Q R ⟨0,1⟩)).1 (errors (strip P Q R 1)).2

def C (P Q R : G) : ℤ := area (errors (strip P Q R ⟨0,1⟩)).1 (errors (strip P Q R ⟨0,1⟩)).2

theorem determinant_form (P Q R Z : G) :
    determinant (strip P Q R Z)=A P Q R*Z.re^2+B P Q R*Z.re*Z.im+C P Q R*Z.im^2 := by
  rw [strip_linear]
  exact OneStarRankFour.determinant_quadratic _ _ Z.re Z.im

def residueCertificate (P Q R : G) (m : ℕ) : Prop :=
  (A P Q R ≠ 0) ∧ (0 < m) ∧ (∀ t : Fin m,
    (t.val : ZMod m)^2 ≠ ((B P Q R^2 - 4*A P Q R*C P Q R : ℤ) : ZMod m))

instance (P Q R : G) (m : ℕ) : Decidable (residueCertificate P Q R m) := by
  unfold residueCertificate
  infer_instance

/-- A nonsquare discriminant excludes all directions over Q, even if a
chosen nonzero direction in Gaussian integers vanishes modulo m. -/
theorem excluded_of_certificate {P Q R S T : G} {a b : ℤ} {m : ℕ}
    (cert : residueCertificate P Q R m) (hs : S≠0) (ht : T≠0)
    (aligned : ∀ j, projected true P Q R S T j=directions a b j) : False := by
  obtain ⟨leading,pos,table⟩ := cert
  let Z := S^4
  have nz : Z.re≠0 ∨ Z.im≠0 := by
    by_contra! h
    apply pow_ne_zero 4 hs
    ext
    · exact h.1
    · exact h.2
  have align := determinant_needed (W:=T^4) (pow_ne_zero 4 ht)
    (fun j => (projected_word P Q R S T j).symm.trans (aligned j))
  change determinant (strip P Q R Z)=0 at align
  rw [determinant_form P Q R Z] at align
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp
    (FivePrimeGrouped.square_of_direction leading nz align)
  let _ : NeZero m := ⟨Nat.ne_of_gt pos⟩
  let q : ZMod m := u
  have disc : ((B P Q R^2-4*A P Q R*C P Q R:ℤ):ZMod m)=q^2 := by
    simpa only [q,Int.cast_pow] using congrArg (fun z : ℤ => (z:ZMod m)) hu
  apply table ⟨q.val,q.val_lt⟩
  simpa only [ZMod.natCast_zmod_val] using disc.symm



def catalogueP : G := ⟨2,1⟩
def catalogueQ (i : Fin 6) : G := ![⟨5,4⟩,⟨5,4⟩,⟨5,4⟩,⟨5,4⟩,⟨5,-4⟩,⟨5,-4⟩] i
def catalogueR (i : Fin 6) : G :=
  ![⟨1592,-885⟩,⟨3921,1120⟩,⟨2885,-2408⟩,⟨3640,-2237⟩,⟨3032,-165⟩,⟨1665,32⟩] i
def catalogueModulus (i : Fin 6) : ℕ := ![7,7,7,7,23,19] i

theorem catalogue_certificates : ∀ i, residueCertificate catalogueP (catalogueQ i) (catalogueR i)
    (catalogueModulus i) := by
  decide +kernel

theorem excluded_catalogue (i : Fin 6) {S T : G} {a b : ℤ} (hs : S≠0) (ht : T≠0)
    (h : ∀ j, projected true catalogueP (catalogueQ i) (catalogueR i) S T j=directions a b j) : False :=
  excluded_of_certificate (catalogue_certificates i) hs ht h

#print axioms excluded_small_41
#print axioms inverse_coordinate
#print axioms distinct_row_types
#print axioms reduced_minor
#print axioms control_aligned
#print axioms control_grid
#print axioms excluded_catalogue
#print axioms first_corner
#print axioms second_corner
#print axioms unflipped_edge
#print axioms unflipped_impossible

end MagicSquareCenter.Witness.FivePrimeThreeStars
