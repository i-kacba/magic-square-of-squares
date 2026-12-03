import MagicSquareResearch.WitnessSixPrimeDoubledEdges

/-! Six simple split primes with three middle indices at the same corner. -/
namespace MagicSquareCenter.Witness.SixPrimeTripleCorner

open ThreePrimeResidual ThreePrimeResidual.Physical

abbrev Row := FivePrimeThreeStars.Row

def raw (P Q R S T U : G) : Fin 4 → G :=
  ![((P*star P)*(Q*star Q)*(R*star R))*S^2*T^2*U^2,
    P^2*Q^2*R^2*(S*star S)*T^2*(star U)^2,
    P^2*Q^2*(star R)^2*S^2*(T*star T)*(star U)^2,
    P^2*(star Q)^2*R^2*(star S)^2*T^2*(U*star U)]

def Aligned (P Q R S T U : Row) (a b : ℤ) : Prop :=
  ∀ j, offset (raw P.z Q.z R.z S.z T.z U.z j) = directions a b j

private theorem layout {P Q R S T U : Row} {a b : ℤ}
    (h : Aligned P Q R S T U a b) {M : Type*} [CommRing M] (f : G →+* M) :
    let w := fun j => diff f (raw P.z Q.z R.z S.z T.z U.z j)
    w 2 = w 0 + w 1 ∧ w 3 = w 0 - w 1 := by
  have ha : offset (raw P.z Q.z R.z S.z T.z U.z 0)=a := h 0
  have hb : offset (raw P.z Q.z R.z S.z T.z U.z 1)=b := h 1
  have hc : offset (raw P.z Q.z R.z S.z T.z U.z 2)=a+b := h 2
  have hd : offset (raw P.z Q.z R.z S.z T.z U.z 3)=a-b := h 3
  constructor
  · simp only [diff_eq,ha,hb,hc,Int.cast_add,mul_add]
  · simp only [diff_eq,ha,hb,hd,Int.cast_sub,mul_sub]

private theorem cd_at_corner {P Q R S T U : Row} {a b : ℤ}
    (h : Aligned P Q R S T U a b) {M : Type*} [CommRing M] (f : G →+* M)
    (z : diff f (raw P.z Q.z R.z S.z T.z U.z 0)=0) :
    diff f (raw P.z Q.z R.z S.z T.z U.z 2)+diff f (raw P.z Q.z R.z S.z T.z U.z 3)=0 := by
  obtain ⟨C,D⟩ := layout h f
  dsimp only at C D
  linear_combination C+D+2*z

private theorem units_for (a b : Row) (ne : a.n≠b.n) (f : G →+* ZMod (a.n^2)) :
    IsUnit (f b.z) ∧ IsUnit (f (star b.z)) := norm_units a.prime b.prime ne b.norm f

private theorem isUnit_two (a : Row) : IsUnit (2 : ZMod (a.n^2)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow a.prime (d:=2) (by decide) (a:=2)).2
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 2) h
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

def inverseBlock (P T U : G) : G := P^2*T*star U

private theorem kill4 {M : Type*} [CommRing M] {x : M} (h : x^2=0) : x^4=0 := by
  rw [show 4=2*2 by decide,pow_mul,h,zero_pow (by decide)]

theorem inverse_at_q {P Q R S T U : Row} {a b : ℤ}
    (qr : Q.n≠R.n) (qs : Q.n≠S.n) (qt : Q.n≠T.n) (qu : Q.n≠U.n)
    (h : Aligned P Q R S T U a b) :
    (↑(Q.n^2):ℤ) ∣ ((inverseBlock P.z T.z U.z)^2).im := by
  obtain ⟨⟨f,k,uQ⟩⟩ := component Q.prime Q.odd Q.norm
  let L := (inverseBlock P.z T.z U.z)^2
  let K := f (star Q.z)^4*f R.z^4*f (star S.z)^4*f T.z^2*f U.z^2
  have uk : IsUnit K := ((((uQ.pow 4).mul ((units_for Q R qr f).1.pow 4)).mul
    ((units_for Q S qs f).2.pow 4)).mul ((units_for Q T qt f).1.pow 2)).mul ((units_for Q U qu f).1.pow 2)
  have z : diff f (raw P.z Q.z R.z S.z T.z U.z 0)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,k]
  have C : diff f (raw P.z Q.z R.z S.z T.z U.z 2)= -(f (star L)*K) := by
    simp [raw,diff,L,K,inverseBlock,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4 k] <;> ring
  have D : diff f (raw P.z Q.z R.z S.z T.z U.z 3)= f L*K := by
    simp [raw,diff,L,K,inverseBlock,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4 k] <;> ring
  have E := cd_at_corner h f z
  rw [C,D] at E
  apply imag_divides Q f L
  apply uk.mul_left_inj.mp
  linear_combination E

theorem inverse_at_r {P Q R S T U : Row} {a b : ℤ}
    (rq : R.n≠Q.n) (rs : R.n≠S.n) (rt : R.n≠T.n) (ru : R.n≠U.n)
    (h : Aligned P Q R S T U a b) :
    (↑(R.n^2):ℤ) ∣ ((inverseBlock P.z T.z U.z)^2).im := by
  obtain ⟨⟨f,k,uR⟩⟩ := component R.prime R.odd R.norm
  let L := (inverseBlock P.z T.z U.z)^2
  let K := f Q.z^4*f (star R.z)^4*f S.z^4*f (star T.z)^2*f (star U.z)^2
  have uk : IsUnit K := ((((((units_for R Q rq f).1.pow 4).mul (uR.pow 4)).mul
    ((units_for R S rs f).1.pow 4)).mul ((units_for R T rt f).2.pow 2)).mul ((units_for R U ru f).2.pow 2))
  have z : diff f (raw P.z Q.z R.z S.z T.z U.z 0)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,k]
  have C : diff f (raw P.z Q.z R.z S.z T.z U.z 2)= f L*K := by
    simp [raw,diff,L,K,inverseBlock,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4 k] <;> ring
  have D : diff f (raw P.z Q.z R.z S.z T.z U.z 3)= -(f (star L)*K) := by
    simp [raw,diff,L,K,inverseBlock,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4 k] <;> ring
  have E := cd_at_corner h f z
  rw [C,D] at E
  apply imag_divides R f L
  apply uk.mul_left_inj.mp
  linear_combination E

theorem inverse_coordinates {P Q R S T U : Row} {a b : ℤ}
    (sep : ∀ i j : Fin 6, i≠j → (![P,Q,R,S,T,U] i).n ≠ (![P,Q,R,S,T,U] j).n)
    (h : Aligned P Q R S T U a b)
    (prim : EFEComposite.Primitive (inverseBlock P.z T.z U.z)) :
    let G₀ := inverseBlock P.z T.z U.z
    ((Q.n:ℤ)^2 ∣ G₀.re ∨ (Q.n:ℤ)^2 ∣ G₀.im) ∧
    ((R.n:ℤ)^2 ∣ G₀.re ∨ (R.n:ℤ)^2 ∣ G₀.im) := by
  have Qd := inverse_at_q (sep 1 2 (by decide)) (sep 1 3 (by decide))
    (sep 1 4 (by decide)) (sep 1 5 (by decide)) h
  have Rd := inverse_at_r (sep 2 1 (by decide)) (sep 2 3 (by decide))
    (sep 2 4 (by decide)) (sep 2 5 (by decide)) h
  change (↑(Q.n^2):ℤ) ∣ ((inverseBlock P.z T.z U.z)^2).im at Qd
  change (↑(R.n^2):ℤ) ∣ ((inverseBlock P.z T.z U.z)^2).im at Rd
  exact ⟨(FivePrimeThreeStars.inverse_coordinate Q.prime Q.odd prim).mp
           (by simpa only [Nat.cast_pow] using Qd),
         (FivePrimeThreeStars.inverse_coordinate R.prime R.odd prim).mp
           (by simpa only [Nat.cast_pow] using Rd)⟩

private theorem split_mod_four (A : Row) : A.n%4=1 := by
  let _ : Fact A.n.Prime := ⟨A.prime⟩
  obtain ⟨⟨f,_,_⟩⟩ := component A.prime A.odd A.norm
  let red : ZMod (A.n^2) →+* ZMod A.n := ZMod.castHom (dvd_pow_self _ (by decide : 2≠0)) _
  let g := red.comp f
  let I : G := ⟨0,1⟩
  have E : g I^2 = -1 := by rw [←map_pow,show I^2= -1 by decide,map_neg,map_one]
  have sq : IsSquare (-1 : ZMod A.n) := ⟨g I,by simpa [pow_two] using E.symm⟩
  have := ZMod.exists_sq_eq_neg_one_iff.mp sq
  have := A.odd
  omega

private theorem small_prime {n : ℕ} (p : n.Prime) (m : n%4=1)
    (n5 : n≠5) (n17 : n≠17) (lt : n<29) : n=13 := by
  have E : ∀ i : Fin 29, i.val.Prime → i.val%4=1 → i.val≠5 → i.val≠17 → i.val=13 := by
    decide +kernel
  exact E ⟨n,lt⟩ p m n5 n17

private theorem no_square_norm (z : ℤ) : z^2≠17425 := by
  intro N
  have N' : |z|^2=17425 := by rw [sq_abs,N]
  rcases le_or_gt |z| 132 with H|H
  · have L := pow_le_pow_left₀ (abs_nonneg z) H 2
    rw [N'] at L
    norm_num at L
  · have H' : (133:ℤ)≤|z| := by omega
    have L := pow_le_pow_left₀ (by decide : (0:ℤ)≤133) H' 2
    rw [N'] at L
    norm_num at L

/-- All orientations at the fixed norms, with no bound assumed on Q, R or S. -/
theorem localized_fibre {P Q R S T U : Row} {a b : ℤ}
    (pn : P.n=5) (tn : T.n=17) (un : U.n=41)
    (sep : ∀ i j : Fin 6, i≠j → (![P,Q,R,S,T,U] i).n ≠ (![P,Q,R,S,T,U] j).n)
    (h : Aligned P Q R S T U a b) : False := by
  have qp : Q.n≠P.n := sep 1 0 (by decide)
  have qt : Q.n≠T.n := sep 1 4 (by decide)
  have rp : R.n≠P.n := sep 2 0 (by decide)
  have rt : R.n≠T.n := sep 2 4 (by decide)
  have qr : Q.n≠R.n := sep 1 2 (by decide)
  have qsmall := small_prime Q.prime (split_mod_four Q) (by rwa [← pn]) (by rwa [← tn])
  have rsmall := small_prime R.prime (split_mod_four R) (by rwa [← pn]) (by rwa [← tn])
  have ql : 13≤Q.n := by by_contra! e; have := qsmall (by omega); omega
  have rl : 13≤R.n := by by_contra! e; have := rsmall (by omega); omega
  have mx : 29≤Q.n ∨ 29≤R.n := by
    by_contra! z
    exact qr ((qsmall z.1).trans (rsmall z.2).symm)
  have low : 13*29≤Q.n*R.n := by
    rcases mx with hq|hr
    · simpa only [Nat.mul_comm] using Nat.mul_le_mul hq rl
    · exact Nat.mul_le_mul ql hr
  let G₀ := inverseBlock P.z T.z U.z
  let C := (G₀^2).im
  have N : normZ G₀=17425 := by
    norm_num [G₀,inverseBlock,normZ_mul,normZ_pow,normZ_star,P.norm,T.norm,U.norm,pn,tn,un]
  have N' : G₀.re^2+G₀.im^2=17425 := N
  have E : C=2*G₀.re*G₀.im := by simp [C,pow_two,Zsqrtd.im_mul] <;> ring
  have nr : G₀.re≠0 := by
    intro z
    apply no_square_norm G₀.im
    simpa [z] using N'
  have ni : G₀.im≠0 := by
    intro z
    apply no_square_norm G₀.re
    simpa [z] using N'
  have nc : C≠0 := by rw [E]; exact mul_ne_zero (mul_ne_zero (by decide) nr) ni
  have Qd := inverse_at_q qr (sep 1 3 (by decide)) qt (sep 1 5 (by decide)) h
  have Rd := inverse_at_r qr.symm (sep 2 3 (by decide)) rt (sep 2 5 (by decide)) h
  have Qdvd : Q.n^2 ∣ C.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr Qd)
  have Rdvd : R.n^2 ∣ C.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr Rd)
  have co : Q.n.Coprime R.n := (Nat.coprime_primes Q.prime R.prime).mpr qr
  have top := Nat.le_of_dvd (Int.natAbs_pos.mpr nc)
    (((co.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd Qdvd Rdvd)
  have lim : C.natAbs ≤ 17425 := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs,abs_le,E]
    push_cast
    constructor <;> nlinarith only [N',sq_nonneg (G₀.re+G₀.im),sq_nonneg (G₀.re-G₀.im)]
  have L := Nat.pow_le_pow_left low 2
  rw [mul_pow,mul_pow] at L
  have impossible := L.trans (top.trans lim)
  norm_num at impossible

def linearCoefficient (P Q R T U : G) : G :=
  let v := raw P Q R 1 T U
  (v 2)^2-2*(v 0)^2-star ((v 3)^2)

theorem linear_needed {P Q R S T U : Row} {a b : ℤ}
    (h : Aligned P Q R S T U a b) :
    (linearCoefficient P.z Q.z R.z T.z U.z*S.z^4).im=0 := by
  let v := raw P.z Q.z R.z 1 T.z U.z
  let w := raw P.z Q.z R.z S.z T.z U.z
  have a0 : (w 0)^2=(v 0)^2*S.z^4 := by
    simp [w,v,raw,star_one,one_mul,mul_one,mul_pow,←pow_mul] <;> ring
  have c2 : (w 2)^2=(v 2)^2*S.z^4 := by
    simp [w,v,raw,star_one,one_mul,mul_one,mul_pow,←pow_mul] <;> ring
  have d3 : (w 3)^2=(v 3)^2*(star S.z)^4 := by
    simp [w,v,raw,star_one,one_mul,mul_one,mul_pow,←pow_mul] <;> ring
  have ha : ((w 0)^2).im=a := h 0
  have hc : ((w 2)^2).im=a+b := h 2
  have hd : ((w 3)^2).im=a-b := h 3
  rw [a0] at ha
  rw [c2] at hc
  rw [d3] at hd
  have hs : (star ((v 3)^2)*S.z^4).im= -a+b := by
    have E : star ((v 3)^2)*S.z^4 = star ((v 3)^2*(star S.z)^4) := by
      simp [star_mul,star_pow,star_star,mul_comm]
    rw [E,Zsqrtd.im_star,hd]
    ring
  change (((v 2)^2-2*(v 0)^2-star ((v 3)^2))*S.z^4).im=0
  rw [sub_mul,sub_mul,Zsqrtd.im_sub,Zsqrtd.im_sub,hc,hs]
  rw [mul_assoc]
  have e : (2*((v 0)^2*S.z^4)).im=2*a := by
    change ((⟨2,0⟩:G)*((v 0)^2*S.z^4)).im=2*a
    simp [Zsqrtd.im_mul,ha]
  rw [e]
  ring

theorem zero_coefficient {A C D : G} (h : C-2*A-star D=0)
    (hc : normZ C=normZ A) (hd : normZ D=normZ A) : C=A := by
  have H := normZ_star D
  rw [← sub_eq_zero.mp h] at H
  have E : 2*normZ (C-A)=normZ C+normZ (C-2*A)-2*normZ A := by
    change 2*normZ (C-A)=normZ C+normZ (C-(⟨2,0⟩:G)*A)-2*normZ A
    simp [normZ,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  rw [H,hc,hd] at E
  have Z : normZ (C-A)=0 := by omega
  have S : (C.re-A.re)^2+(C.im-A.im)^2=0 := by
    simpa [normZ,Zsqrtd.re_sub,Zsqrtd.im_sub] using Z
  ext
  · by_contra n
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr n))
      (sq_nonneg _))) S
  · by_contra n
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr n)))) S

def rowTypes : Fin 6 → Fin 4 → ℤ :=
  ![![0,1,1,1],![0,1,1,-1],![0,1,-1,1],![1,0,1,-1],![1,1,0,1],![1,-1,-1,0]]

theorem distinct_row_types : ∀ i j : Fin 6, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

theorem full_rank_minor :
    (!![0,1,1,1;0,1,1,-1;0,1,-1,1;1,0,1,-1]:Matrix (Fin 4) (Fin 4) ℤ).det=4 := by
  decide +kernel

def crtWords : Fin 4 → G :=
  raw ⟨2,1⟩ ⟨3,2⟩ ⟨4,1⟩ ⟨5899,2144⟩ ⟨31507,23112⟩ ⟨12675,-2312⟩

def crtErrors : ℤ × ℤ :=
  let v := fun j => offset (crtWords j)
  (v 2-v 0-v 1,v 3-v 0+v 1)

theorem crt_control :
    (5*13*17:ℤ)^2 ∣ crtErrors.1 ∧ (5*13*17:ℤ)^2 ∣ crtErrors.2 ∧
    crtErrors.1≠0 ∧ crtErrors.2≠0 ∧
    normZ (⟨31507,23112⟩:G)%8=1 ∧ normZ (⟨12675,-2312⟩:G)%8=1 := by
  decide +kernel

def controlWords : Fin 4 → G :=
  raw ⟨-9,46⟩ ⟨3,-2⟩ ⟨-9,46⟩ ⟨5,12⟩ ⟨-119,-120⟩ ⟨5,12⟩

def controlB := offset (controlWords 1)
def controlGrid : Fin 3 → Fin 3 → ℤ := grid (13^30) 0 controlB
def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![13,17,7],![7,13,17],![17,7,13]]

theorem control_aligned : ∀ j, offset (controlWords j)=directions 0 controlB j := by
  decide +kernel

theorem control_grid :
    (∀ i j, 0 < controlRoots i j ∧ (13^14*controlRoots i j)^2=controlGrid i j) ∧
    Lines controlGrid (3*13^30) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

#print axioms inverse_at_q
#print axioms inverse_at_r
#print axioms inverse_coordinates
#print axioms localized_fibre
#print axioms linear_needed
#print axioms zero_coefficient
#print axioms distinct_row_types
#print axioms full_rank_minor
#print axioms crt_control
#print axioms control_aligned
#print axioms control_grid

end MagicSquareCenter.Witness.SixPrimeTripleCorner
