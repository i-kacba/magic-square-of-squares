import MagicSquareResearch.WitnessFivePrimeFiveStars

/-! Six distinct rows, with multiplicities (2,2,1,1) of balanced
indices in the physical directions. -/
namespace MagicSquareCenter.Witness.SixPrimeDoubledCorners

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (signedG)
open FivePrimeFiveStars (sectionAt homogeneous)

abbrev Row := FivePrimeThreeStars.Row

private theorem units_for (a b : Row) (ne : a.n≠b.n) (f : G →+* ZMod (a.n^2)) :
    IsUnit (f b.z) ∧ IsUnit (f (star b.z)) := norm_units a.prime b.prime ne b.norm f

def raw (P Q R S T U : G) : Fin 4 → G :=
  ![(P*star P)*(Q*star Q)*R^2*S^2*T^2*U^2,
    P^2*Q^2*((R*star R)*(S*star S))*(star T)^2*U^2,
    (star P)^2*(star Q)^2*(star R)^2*(star S)^2*(T*star T)*U^2,
    P^2*(star Q)^2*R^2*(star S)^2*T^2*(U*star U)]

def projectionSign : Fin 4 → Bool := ![true,true,true,false]

def projected (P Q R S T U : G) (j : Fin 4) :=
  (signedG (projectionSign j) ((raw P Q R S T U j)^2)).im

def Aligned (P Q R S T U : Row) (a b : ℤ) : Prop :=
  ∀ j, projected P.z Q.z R.z S.z T.z U.z j=directions a b j

private theorem diff_layout {P Q R S T U : Row} {a b : ℤ}
    (h : Aligned P Q R S T U a b) {M : Type*} [CommRing M] (f : G →+* M) :
    diff f (raw P.z Q.z R.z S.z T.z U.z 2)=
      diff f (raw P.z Q.z R.z S.z T.z U.z 0)+diff f (raw P.z Q.z R.z S.z T.z U.z 1) ∧
    -diff f (raw P.z Q.z R.z S.z T.z U.z 3)=
      diff f (raw P.z Q.z R.z S.z T.z U.z 0)-diff f (raw P.z Q.z R.z S.z T.z U.z 1) := by
  have ha : offset (raw P.z Q.z R.z S.z T.z U.z 0)=a := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 0
  have hb : offset (raw P.z Q.z R.z S.z T.z U.z 1)=b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 1
  have hc : offset (raw P.z Q.z R.z S.z T.z U.z 2)=a+b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 2
  have hd : -offset (raw P.z Q.z R.z S.z T.z U.z 3)=a-b := by
    simpa [projected,projectionSign,signedG,offset,directions,Zsqrtd.im_neg] using h 3
  constructor
  · simp only [diff_eq,ha,hb,hc,Int.cast_add,mul_add]
  · simp only [diff_eq,ha,hb,←mul_neg,←Int.cast_neg,hd,Int.cast_sub,mul_sub]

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

theorem first_edge {P Q R S T U : Row} {a b : ℤ}
    (tp : T.n≠P.n) (tq : T.n≠Q.n) (tr : T.n≠R.n) (ts : T.n≠S.n)
    (h : Aligned P Q R S T U a b) :
    (↑(T.n^2):ℤ) ∣ ((P.z*Q.z*R.z*S.z*U.z^2)^2).im := by
  obtain ⟨⟨f,kill,uT⟩⟩ := component T.prime T.odd T.norm
  have kill4 : f T.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw P.z Q.z R.z S.z T.z U.z 2)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).1
  rw [Z] at L
  let W := (P.z*Q.z*R.z*S.z*U.z^2)^2
  let K := f P.z^2*f Q.z^2*f (star R.z)^2*f (star S.z)^2*f (star T.z)^4
  have uK : IsUnit K :=
    (((((units_for T P tp f).1.pow 2).mul ((units_for T Q tq f).1.pow 2)).mul
          ((units_for T R tr f).2.pow 2)).mul ((units_for T S ts f).2.pow 2)).mul (uT.pow 4)
  have A0 : diff f (raw P.z Q.z R.z S.z T.z U.z 0)= -(f (star W)*K) := by
    simp [raw,W,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have B1 : diff f (raw P.z Q.z R.z S.z T.z U.z 1)= f W*K := by
    simp [raw,W,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [A0,B1] at L
  apply imag_divides T f _
  apply uK.mul_left_inj.mp
  linear_combination -L

theorem second_edge {P Q R S T U : Row} {a b : ℤ}
    (up : U.n≠P.n) (uq : U.n≠Q.n) (ur : U.n≠R.n) (us : U.n≠S.n)
    (h : Aligned P Q R S T U a b) :
    (↑(U.n^2):ℤ) ∣ ((P.z*Q.z*star R.z*star S.z*(star T.z)^2)^2).im := by
  obtain ⟨⟨f,kill,uU⟩⟩ := component U.prime U.odd U.norm
  have kill4 : f U.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw P.z Q.z R.z S.z T.z U.z 3)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).2
  rw [Z,neg_zero] at L
  let W := (P.z*Q.z*star R.z*star S.z*(star T.z)^2)^2
  let K := f (star P.z)^2*f (star Q.z)^2*f (star R.z)^2*f (star S.z)^2*f (star U.z)^4
  have uK : IsUnit K :=
    (((((units_for U P up f).2.pow 2).mul ((units_for U Q uq f).2.pow 2)).mul
          ((units_for U R ur f).2.pow 2)).mul ((units_for U S us f).2.pow 2)).mul (uU.pow 4)
  have A0 : diff f (raw P.z Q.z R.z S.z T.z U.z 0)= -(f W*K) := by
    simp [raw,W,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have B1 : diff f (raw P.z Q.z R.z S.z T.z U.z 1)= -(f (star W)*K) := by
    simp [raw,W,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [A0,B1] at L
  apply imag_divides U f _
  apply uK.mul_left_inj.mp
  linear_combination L

theorem first_corner_cube {A : Type*} [CommRing A] {B E F J : A} (u : IsUnit F)
    (c : F^2= -B*E) (d : J*F=B*E^2) : F^3=B*J := by
  apply u.mul_left_inj.mp
  linear_combination (F^2-B*E)*c-B*d

theorem second_corner_cube {A : Type*} [CommRing A] {B E F J : A} (u : IsUnit B)
    (c : E*F^2= -B) (d : J*E^2*F=B) : F^3=J*B := by
  apply u.mul_left_inj.mp
  linear_combination -F^3*d+J*(E*F^2-B)*c

theorem no_all_plus_cycle {m n t : ℤ} (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (a : m^2 < n*t) (b : n^2 < m*t) (c : t^2 < m*n) : False := by
  have ab := (mul_lt_mul_of_pos_right a (show 0 < n^2 by positivity)).trans
    (mul_lt_mul_of_pos_left b (show 0 < n*t by positivity))
  have D := mul_lt_mul_of_pos_left c (show 0 < m*n by positivity)
  nlinarith only [ab,D]

private theorem cancel_bound {a b k : ℤ} (hk : 0 < k) (h : k*a ≤ k*b) : a ≤ b := by
  by_contra! h'
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' hk)

/-- A single odd prime square must land in one coordinate. -/
theorem primitive_fourth_bound (a : Row) {w : G} (prim : EFEComposite.Primitive w)
    (odd : Odd (normZ w)) (large : 1 < normZ w)
    (dv : (↑(a.n^2):ℤ) ∣ (w^2).im) : (a.n:ℤ)^4 ≤ normZ w := by
  have E : (a.n:ℤ)^2 ∣ (w^2).im := by simpa only [Nat.cast_pow] using dv
  have nz : w.re≠0 ∧ w.im≠0 := by
    simpa using EFEComposite.pow_off_axes prim odd large (by decide : 0 < 1)
  have L := (FivePrimeThreeStars.inverse_coordinate a.prime a.odd prim).mp E
  have co {x : ℤ} (nx : x≠0) (h : (a.n:ℤ)^2 ∣ x) : (a.n:ℤ)^4 ≤ x^2 := by
    have H := Int.le_of_dvd (abs_pos.mpr nx) (show (a.n:ℤ)^2 ∣ |x| by rwa [dvd_abs])
    have B := pow_le_pow_left₀ (by positivity : 0 ≤ (a.n:ℤ)^2) H 2
    rw [sq_abs] at B
    nlinarith only [B]
  change (a.n:ℤ)^4 ≤ w.re^2+w.im^2
  rcases L with h|h
  · nlinarith only [co nz.1 h,sq_nonneg w.im]
  · nlinarith only [co nz.2 h,sq_nonneg w.re]

theorem edge_disk {m t u : ℤ} (hm : 0 < m) (ht : 0 < t) (hu : 0 < u)
    (a : t^4 ≤ m*u^2) (b : u^4 ≤ m*t^2) : t^2 ≤ m ∧ u^2 ≤ m := by
  rcases le_total (t^2) (u^2) with h|h
  · have h' := mul_le_mul_of_nonneg_left h hm.le
    have V : u^2 ≤ m := cancel_bound (show 0 < u^2 by positivity) (by nlinarith only [b,h'])
    exact ⟨h.trans V,V⟩
  · have h' := mul_le_mul_of_nonneg_left h hm.le
    have V : t^2 ≤ m := cancel_bound (show 0 < t^2 by positivity) (by nlinarith only [a,h'])
    exact ⟨V,h.trans V⟩

/-- Prime squares in a shared imaginary congruence can divide different
coordinates of the primitive mixed word. -/
theorem composite_coordinate_example :
    Nat.Coprime 25 338 ∧ (65:ℤ)^2 ∣ 2*25*338 ∧ (25:ℤ)^2+338^2 < 65^4 := by
  decide +kernel

def rowTypes : Fin 6 → Fin 4 → ℤ :=
  ![![0,1,-1,1],![0,1,-1,-1],![1,0,-1,1],![1,0,-1,-1],![1,-1,0,1],![1,1,1,0]]

theorem distinct_row_types : ∀ i j : Fin 6, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

theorem full_rank_minor :
    (!![0,1,-1,1;0,1,-1,-1;1,0,-1,1;1,1,1,0]:Matrix (Fin 4) (Fin 4) ℤ).det=6 := by
  decide +kernel

def coeff (P Q R S : G) : Fin 4 → G :=
  ![((P*star P)*(Q*star Q))^2*R^4*S^4,
    P^4*Q^4*((R*star R)*(S*star S))^2,
    (star P)^4*(star Q)^4*(star R)^4*(star S)^4,
    -(P^4*(star Q)^4*R^4*(star S)^4)]

def words (P Q R S Z W : G) (K L : ℤ) : Fin 4 → G :=
  ![W*coeff P Q R S 0*Z, W*coeff P Q R S 1*star Z,
    W*coeff P Q R S 2*(K:G), (L:G)*coeff P Q R S 3*Z]

private theorem scale_norm (S : G) : (normZ S : G)=S*star S := by
  change (⟨normZ S,0⟩ : G)=S*star S
  ext <;> simp [normZ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

theorem projected_word (P Q R S T U : G) (j : Fin 4) :
    projected P Q R S T U j =
      (words P Q R S (T^4) (U^4) (normZ T^2) (normZ U^2) j).im := by
  have N (U : G) : ((normZ U^2 : ℤ):G)=(U*star U)^2 := by rw [Int.cast_pow,scale_norm]
  apply congrArg Zsqrtd.im
  fin_cases j <;> simp [projectionSign,signedG,raw,words,coeff,N,mul_pow,←pow_mul,star_pow] <;> ring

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

private theorem section_identity {F H W : G} {j L : ℤ}
    (hF : (W*F).im=0) (hH : (W*H).im=L*j)
    (hN : normZ W=L^2) (hL : L≠0) :
    (star F*H).im^2-normZ F*j^2=0 := by
  by_cases z : F=0
  · simp [z,normZ]
  have E : (W*F).re*(star F*H).im=normZ F*(W*H).im := by
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,normZ,Zsqrtd.re_star,Zsqrtd.im_star] at hF ⊢
    linear_combination -(F.re*H.re+F.im*H.im)*hF
  have M := normZ_mul W F
  change (W*F).re^2+(W*F).im^2=normZ W*normZ F at M
  rw [hF] at M
  have M' : (W*F).re^2=L^2*normZ F := by simpa [hN] using M
  have E2 := congrArg (fun x : ℤ => x^2) E
  rw [mul_pow,mul_pow,M',hH,mul_pow] at E2
  have G : (normZ F*L^2)*((star F*H).im^2-normZ F*j^2)=0 := by
    linear_combination E2
  exact (mul_eq_zero.mp G).resolve_left (mul_ne_zero (norm_nonzero F z) (pow_ne_zero 2 hL))

def reducedCoeff (P Q R S : G) (i : Fin 4) : G :=
  if i=2 then -star (coeff P Q R S i) else coeff P Q R S i

def sectionPolynomial (P Q R S : G) (x y K : ℤ) : ℤ :=
  let a := fun i => ((reducedCoeff P Q R S i).re,(reducedCoeff P Q R S i).im)
  sectionAt (a 0) (a 1) (a 2) (a 3) x y K

theorem section_needed {P Q R S T U : G} {a b : ℤ} (hU : U≠0)
    (h : ∀ j, projected P Q R S T U j=directions a b j) :
    sectionPolynomial P Q R S (T^4).re (T^4).im (normZ T^2)=0 := by
  let Z := T^4
  let W := U^4
  let K := normZ T^2
  let L := normZ U^2
  let A := coeff P Q R S 0*Z
  let B := coeff P Q R S 1*star Z
  let C := (⟨K,0⟩:G)*coeff P Q R S 2
  let D := coeff P Q R S 3*Z
  let F := C-A-B
  let H := A-B
  have E i := (projected_word P Q R S T U i).symm.trans (h i)
  have ea : (W*A).im=a := by simpa [words,Z,W,K,L,A,mul_assoc,directions] using E 0
  have eb : (W*B).im=b := by simpa [words,Z,W,K,L,B,mul_assoc,directions] using E 1
  have ec : (W*C).im=a+b := by
    have e := E 2
    change (W*coeff P Q R S 2*(⟨K,0⟩:G)).im=a+b at e
    rw [show W*C=W*coeff P Q R S 2*(⟨K,0⟩:G) by dsimp [C]; ring]
    exact e
  have ed : ((L:G)*D).im=a-b := by simpa [words,Z,W,K,L,D,mul_assoc,directions] using E 3
  have hF : (W*F).im=0 := by
    change (W*(C-A-B)).im=0
    rw [mul_sub,mul_sub,Zsqrtd.im_sub,Zsqrtd.im_sub,ec,ea,eb] <;> ring
  have C' : ((L:G)*D).im=L*D.im := by
    change ((⟨L,0⟩:G)*D).im=_
    simp [Zsqrtd.im_mul]
  have hH : (W*H).im=L*D.im := by
    change (W*(A-B)).im=L*D.im
    rw [mul_sub,Zsqrtd.im_sub,ea,eb,←C',ed]
  have hN : normZ W=L^2 := by unfold W L; rw [normZ_pow]; ring
  have E' := section_identity hF hH hN (pow_ne_zero 2 (norm_nonzero U hU))
  convert E' using 1
  change sectionPolynomial P Q R S Z.re Z.im K=_
  simp [sectionPolynomial,sectionAt,reducedCoeff,F,H,A,B,C,D,normZ,Zsqrtd.re_mul,Zsqrtd.im_mul,
    Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_neg,Zsqrtd.im_neg,Zsqrtd.re_star,Zsqrtd.im_star] <;> ring

def base : G := ⟨3,2⟩
def ctrlP : G := star base
def ctrlQ : G := base^2
def ctrlR : G := star base
def ctrlS : G := base
def ctrlT : G := base^2
def ctrlU : G := (star base)^2
def ctrlB : ℤ := projected ctrlP ctrlQ ctrlR ctrlS ctrlT ctrlU 1
def ctrlGrid : Fin 3 → Fin 3 → ℤ := grid (13^18) 0 ctrlB
def roots : Fin 3 → Fin 3 → ℤ :=
  ![![2197,2863,1207],![1207,2197,2863],![2863,1207,2197]]

theorem control_aligned : ∀ i,
    projected ctrlP ctrlQ ctrlR ctrlS ctrlT ctrlU i=directions 0 ctrlB i := by
  decide +kernel

theorem control_grid :
    (∀ i j, 0<roots i j ∧ (13^6*roots i j)^2=ctrlGrid i j) ∧
    Lines ctrlGrid (3*13^18) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

def sampleP : G := ⟨2,1⟩
def sampleQ : G := ⟨3,2⟩
def sampleR : G := ⟨4,1⟩
def sampleS : G := ⟨5,2⟩

def sampleCoeff (i : Fin 4) : ZMod 19 × ZMod 19 :=
  let c := reducedCoeff sampleP sampleQ sampleR sampleS i
  (c.re,c.im)

theorem sample_residues : ∀ x y : Fin 19,
    (x.val : ZMod 19)^2+(y.val : ZMod 19)^2=1 →
    sectionAt (sampleCoeff 0) (sampleCoeff 1) (sampleCoeff 2) (sampleCoeff 3)
      (x.val : ZMod 19) (y.val : ZMod 19) 1≠0 := by
  decide +kernel

/-- This fibre is impossible for all nonzero U and for all T whose
norm is a unit modulo 19. -/
theorem sample_excluded {T U : G} {a b : ℤ} (hU : U≠0)
    (hT : (normZ T : ZMod 19)≠0)
    (h : ∀ j, projected sampleP sampleQ sampleR sampleS T U j=directions a b j) : False := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  let Z := T^4
  let K : ZMod 19 := (normZ T : ZMod 19)^2
  have nz : K≠0 := pow_ne_zero 2 hT
  let x : ZMod 19 := (Z.re:ZMod 19)/K
  let y : ZMod 19 := (Z.im:ZMod 19)/K
  have hx : K*x=(Z.re:ZMod 19) := by dsimp only [x]; rw [mul_comm,div_mul_cancel₀ _ nz]
  have hy : K*y=(Z.im:ZMod 19) := by dsimp only [y]; rw [mul_comm,div_mul_cancel₀ _ nz]
  have E : Z.re^2+Z.im^2=(normZ T^2)^2 := by
    change normZ (T^4)=_
    rw [normZ_pow]
    ring
  have E' : (Z.re:ZMod 19)^2+(Z.im:ZMod 19)^2=K^2 := by
    simpa only [K,Int.cast_add,Int.cast_pow] using congrArg (fun z : ℤ => (z:ZMod 19)) E
  have circ : x^2+y^2=1 := by
    rw [←hx,←hy,mul_pow,mul_pow,←mul_add] at E'
    exact mul_left_cancel₀ (pow_ne_zero 2 nz) (by simpa using E')
  have L := section_needed hU h
  have LM : sectionAt (sampleCoeff 0) (sampleCoeff 1) (sampleCoeff 2) (sampleCoeff 3)
      (Z.re:ZMod 19) (Z.im:ZMod 19) K=0 := by
    simpa [sectionPolynomial,sectionAt,sampleCoeff,K,Z] using congrArg (fun z : ℤ => (z:ZMod 19)) L
  rw [←hx,←hy,homogeneous] at LM
  have v := (mul_eq_zero.mp LM).resolve_left (pow_ne_zero 4 nz)
  have no := sample_residues ⟨x.val, x.val_lt⟩ ⟨y.val,y.val_lt⟩
  have no' : x^2+y^2=1 → sectionAt (sampleCoeff 0) (sampleCoeff 1) (sampleCoeff 2) (sampleCoeff 3)
      x y 1≠0 := by simpa only [ZMod.natCast_zmod_val] using no
  exact no' circ v

theorem sample_excluded_split_prime {T U : G} {s : ℕ} {a b : ℤ} (hU : U≠0)
    (hs : s.Prime) (split : s%4=1) (norm : normZ T=s)
    (h : ∀ j, projected sampleP sampleQ sampleR sampleS T U j=directions a b j) : False := by
  apply sample_excluded hU _ h
  intro hn
  have dvd : (19:ℤ) ∣ (s:ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa [norm] using hn)
  have dvs : 19∣s := by exact_mod_cast dvd
  rcases (Nat.dvd_prime hs).mp dvs with h'|h'
  · omega
  · omega

def crtT : G := ⟨100421,-14070⟩
def crtU : G := ⟨97961,49836⟩

def crtErrors : ℤ × ℤ :=
  let v := projected sampleP sampleQ sampleR sampleS crtT crtU
  (v 2-v 0-v 1,v 3-v 0+v 1)

/-- The local control satisfies both physical equations modulo the two
corner modules, and both errors are nonzero over the integers. -/
theorem crt_control :
    (5*13*17*29:ℤ)^2 ∣ crtErrors.1 ∧
    (5*13*17*29:ℤ)^2 ∣ crtErrors.2 ∧ crtErrors.1≠0 ∧ crtErrors.2≠0 := by
  decide +kernel

#print axioms crt_control
#print axioms primitive_fourth_bound
#print axioms first_edge
#print axioms second_edge
#print axioms first_corner_cube
#print axioms second_corner_cube
#print axioms no_all_plus_cycle
#print axioms edge_disk
#print axioms composite_coordinate_example
#print axioms distinct_row_types
#print axioms full_rank_minor
#print axioms section_needed
#print axioms sample_excluded_split_prime
#print axioms control_aligned
#print axioms control_grid

end MagicSquareCenter.Witness.SixPrimeDoubledCorners
