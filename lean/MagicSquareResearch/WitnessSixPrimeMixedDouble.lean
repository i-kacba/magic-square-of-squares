import MagicSquareResearch.WitnessSixPrimeDoubledCorners

/-! Doubled corner and edge projections for six simple split primes. -/
namespace MagicSquareCenter.Witness.SixPrimeMixedDouble

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (signedG)

abbrev Row := FivePrimeThreeStars.Row

private theorem units_for (a b : Row) (ne : a.n≠b.n) (f : G →+* ZMod (a.n^2)) :
    IsUnit (f b.z) ∧ IsUnit (f (star b.z)) := norm_units a.prime b.prime ne b.norm f

def raw (P Q R S T U : G) : Fin 4 → G :=
  ![(P*star P)*(Q*star Q)*R^2*S^2*T^2*U^2,
    P^2*Q^2*(R*star R)*S^2*T^2*U^2,
    (star P)^2*Q^2*R^2*((S*star S)*(T*star T))*(star U)^2,
    P^2*(star Q)^2*R^2*S^2*(star T)^2*(U*star U)]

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

private theorem real_divides (a : Row) (f : G →+* ZMod (a.n^2)) (w : G)
    (h : f w= -f (star w)) : (↑(a.n^2):ℤ) ∣ w.re := by
  have e : w+star w=(2:G)*(w.re:ℤ) := by
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  have eq := congrArg f e
  simp only [map_add,map_mul,map_ofNat,map_intCast,h,neg_add_cancel] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((isUnit_two a).mul_right_inj.mp (by simpa using eq.symm))

def mixedAB (P Q R : G) : G := P*Q*star R
def mixedAC (P Q S T U : G) : G := P*star Q*S*T*U^2

private def factorAB {M : Type*} [CommRing M] (f : G →+* M) (P Q R S T U : G) : M :=
  f (star P)^2*f (star Q)^2*f (star R)^2*f (star S)^4*f (star T)^4*f (star U)^4

private theorem kill_four {M : Type*} [CommRing M] {x : M} (h : x^2=0) : x^4=0 := by
  rw [show 4=2*2 by decide,pow_mul,h,zero_pow (by decide)]

private theorem compare_ab {M : Type*} [CommRing M] (f : G →+* M) (P Q R S T U : G)
    (kill : f S^2=0 ∨ f T^2=0 ∨ f U^2=0) :
    let W := (mixedAB P Q R)^2
    let K := factorAB f P Q R S T U
    diff f (raw P Q R S T U 0)= -(f W*K) ∧
    diff f (raw P Q R S T U 1)= -(f (star W)*K) := by
  rcases kill with h|h|h
  all_goals
    have H := kill_four h
    constructor <;> simp [raw,diff,mixedAB,factorAB,star_mul,star_pow,star_star,
      map_mul,map_pow,mul_pow,←pow_mul,h,H] <;> ring

/-- At the doubled edge the coefficient two is forced by both equations. -/
theorem c_physical {P Q R S T U : Row} {a b : ℤ} {M : Type*} [CommRing M]
    (f : G →+* M) (h : Aligned P Q R S T U a b)
    (z : diff f (raw P.z Q.z R.z S.z T.z U.z 2)=0) :
    diff f (raw P.z Q.z R.z S.z T.z U.z 1)= -diff f (raw P.z Q.z R.z S.z T.z U.z 0) ∧
    -diff f (raw P.z Q.z R.z S.z T.z U.z 3)=2*diff f (raw P.z Q.z R.z S.z T.z U.z 0) := by
  have L := (diff_layout h f).1
  have D := (diff_layout h f).2
  rw [z] at L
  constructor
  · linear_combination -L
  · linear_combination D+L

private theorem c_divides {A P Q R S T U : Row} {a b : ℤ} (f : G →+* ZMod (A.n^2))
    (kill : f S.z^2=0 ∨ f T.z^2=0 ∨ f U.z^2=0)
    (unit : IsUnit (factorAB f P.z Q.z R.z S.z T.z U.z))
    (z : diff f (raw P.z Q.z R.z S.z T.z U.z 2)=0)
    (h : Aligned P Q R S T U a b) :
    (↑(A.n^2):ℤ) ∣ ((mixedAB P.z Q.z R.z)^2).re := by
  have L := (c_physical f h z).1
  obtain ⟨A0,B1⟩ := compare_ab f P.z Q.z R.z S.z T.z U.z kill
  rw [A0,B1] at L
  apply real_divides A f _
  apply unit.mul_left_inj.mp
  linear_combination -L

theorem c_at_s {P Q R S T U : Row} {a b : ℤ}
    (sp : S.n≠P.n) (sq : S.n≠Q.n) (sr : S.n≠R.n)
    (st : S.n≠T.n) (su : S.n≠U.n) (h : Aligned P Q R S T U a b) :
    (↑(S.n^2):ℤ) ∣ ((mixedAB P.z Q.z R.z)^2).re := by
  obtain ⟨⟨f,kill,uA⟩⟩ := component S.prime S.odd S.norm
  have K : IsUnit (factorAB f P.z Q.z R.z S.z T.z U.z) :=
    ((((((units_for S P sp f).2.pow 2).mul ((units_for S Q sq f).2.pow 2)).mul
      ((units_for S R sr f).2.pow 2)).mul (uA.pow 4)).mul ((units_for S T st f).2.pow 4)).mul ((units_for S U su f).2.pow 4)
  have Z : diff f (raw P.z Q.z R.z S.z T.z U.z 2)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  exact c_divides f (Or.inl kill) K Z h

theorem c_at_t {P Q R S T U : Row} {a b : ℤ}
    (tp : T.n≠P.n) (tq : T.n≠Q.n) (tr : T.n≠R.n)
    (ts : T.n≠S.n) (tu : T.n≠U.n) (h : Aligned P Q R S T U a b) :
    (↑(T.n^2):ℤ) ∣ ((mixedAB P.z Q.z R.z)^2).re := by
  obtain ⟨⟨f,kill,uA⟩⟩ := component T.prime T.odd T.norm
  have K : IsUnit (factorAB f P.z Q.z R.z S.z T.z U.z) :=
    ((((((units_for T P tp f).2.pow 2).mul ((units_for T Q tq f).2.pow 2)).mul
      ((units_for T R tr f).2.pow 2)).mul ((units_for T S ts f).2.pow 4)).mul (uA.pow 4)).mul ((units_for T U tu f).2.pow 4)
  have Z : diff f (raw P.z Q.z R.z S.z T.z U.z 2)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  exact c_divides f (Or.inr (Or.inl kill)) K Z h

theorem d_projection {P Q R S T U : Row} {a b : ℤ}
    (up : U.n≠P.n) (uq : U.n≠Q.n) (ur : U.n≠R.n) (us : U.n≠S.n) (ut : U.n≠T.n)
    (h : Aligned P Q R S T U a b) :
    (↑(U.n^2):ℤ) ∣ ((mixedAB P.z Q.z R.z)^2).im := by
  obtain ⟨⟨f,kill,uU⟩⟩ := component U.prime U.odd U.norm
  have K : IsUnit (factorAB f P.z Q.z R.z S.z T.z U.z) :=
    ((((((units_for U P up f).2.pow 2).mul ((units_for U Q uq f).2.pow 2)).mul
      ((units_for U R ur f).2.pow 2)).mul ((units_for U S us f).2.pow 4)).mul
      ((units_for U T ut f).2.pow 4)).mul (uU.pow 4)
  have Z : diff f (raw P.z Q.z R.z S.z T.z U.z 3)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).2
  obtain ⟨A0,B1⟩ := compare_ab f P.z Q.z R.z S.z T.z U.z (Or.inr (Or.inr kill))
  rw [Z,neg_zero,A0,B1] at L
  apply imag_divides U f _
  apply K.mul_left_inj.mp
  linear_combination L

theorem b_projection {P Q R S T U : Row} {a b : ℤ}
    (rp : R.n≠P.n) (rq : R.n≠Q.n) (rs : R.n≠S.n) (rt : R.n≠T.n) (ru : R.n≠U.n)
    (h : Aligned P Q R S T U a b) :
    (↑(R.n^2):ℤ) ∣ ((mixedAC P.z Q.z S.z T.z U.z)^2).im := by
  obtain ⟨⟨f,kill,uR⟩⟩ := component R.prime R.odd R.norm
  have kill4 := kill_four kill
  have Z : diff f (raw P.z Q.z R.z S.z T.z U.z 1)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).1
  rw [Z,add_zero] at L
  let W := (mixedAC P.z Q.z S.z T.z U.z)^2
  let K := f P.z^2*f (star Q.z)^2*f (star R.z)^4*f (star S.z)^2*f (star T.z)^2
  have uK : IsUnit K :=
    (((((units_for R P rp f).1.pow 2).mul ((units_for R Q rq f).2.pow 2)).mul
      (uR.pow 4)).mul ((units_for R S rs f).2.pow 2)).mul ((units_for R T rt f).2.pow 2)
  have A0 : diff f (raw P.z Q.z R.z S.z T.z U.z 0)= -(f (star W)*K) := by
    simp [raw,W,mixedAC,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have C2 : diff f (raw P.z Q.z R.z S.z T.z U.z 2)= -(f W*K) := by
    simp [raw,W,mixedAC,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [A0,C2] at L
  apply imag_divides R f _
  apply uK.mul_left_inj.mp
  linear_combination -L

/-- The diagonal union uses primality of the modulus base. -/
theorem real_lines {p : ℕ} (hp : p.Prime) (op : p%2=1)
    {w : G} (prim : EFEComposite.Primitive w) (dvd : (p:ℤ)^2 ∣ (w^2).re) :
    (p:ℤ)^2 ∣ w.re+w.im ∨ (p:ℤ)^2 ∣ w.re-w.im := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have H := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    have P : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
    have eq : p=2 := by omega
    omega
  have E : (w^2).re=(w.re+w.im)*(w.re-w.im) := by
    simp [pow_two,Zsqrtd.re_mul] <;> ring
  rw [E] at dvd
  by_cases a : (p:ℤ) ∣ w.re+w.im
  · have b : ¬(p:ℤ) ∣ w.re-w.im := by
      intro b
      have L : (p:ℤ) ∣ 2*w.re := by
        rw [←show (w.re+w.im)+(w.re-w.im)=2*w.re by ring]
        exact dvd_add a b
      have H : (p:ℤ) ∣ 2*w.im := by
        rw [←show (w.re+w.im)-(w.re-w.im)=2*w.im by ring]
        exact dvd_sub a b
      have l := (pr.dvd_mul.mp L).resolve_left h2
      have h := (pr.dvd_mul.mp H).resolve_left h2
      have e : p∣1 := by
        rw [←prim.gcd_eq_one]
        exact Nat.dvd_gcd (Int.natCast_dvd.mp l) (Int.natCast_dvd.mp h)
      exact hp.ne_one (Nat.dvd_one.mp e)
    exact Or.inl (pr.pow_dvd_of_dvd_mul_right 2 b dvd)
  · exact Or.inr (pr.pow_dvd_of_dvd_mul_left 2 a dvd)

/-- Eliminate the missing phase from the two equations at q. -/
theorem q_elimination {A : Type*} [CommRing A] {X Z W V F : A}
    (c : X^2*W*V*F^2=Z) (d : X^2*Z*W^2*F= -1) :
    V=X^2*Z^3*W^3 := by
  have D := congrArg (fun x : A => x^2) d
  linear_combination X^2*Z^2*W^3*c-V*D

private theorem cancel_bound {a b k : ℤ} (hk : 0 < k) (h : k*a ≤ k*b) : a ≤ b := by
  by_contra! h'
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' hk)

theorem norm_bounds {m n r u : ℤ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (a : r^4 ≤ m*n*u^2) (b : u^4 ≤ m*r) : r^7 ≤ m^3*n^2 := by
  apply cancel_bound (k:=r) hr
  have H := mul_le_mul a a (by positivity : 0 ≤ r^4) (by positivity : 0 ≤ m*n*u^2)
  have J := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ m^2*n^2)
  nlinarith only [H,J]

theorem local_residues : ∀ k : Fin 13,
    ¬ (6497:ℤ) ∣ 1681^2+(289*((k.val:ℤ)-6))^2 := by
  decide +kernel

private theorem diag_bound {x y r : ℤ} (h : x^2+y^2=2*6497*r) (rb : r ≤ 280) :
    -2000 < x ∧ x < 2000 := by
  apply abs_lt.mp
  apply (sq_lt_sq₀ (abs_nonneg _) (by decide : (0:ℤ) ≤ 2000)).mp
  rw [sq_abs]
  nlinarith only [h,rb,sq_nonneg y]

private theorem large_diag {x : ℤ} (h : -2000 < x ∧ x < 2000) (nz : x≠0)
    (d : (1681:ℤ) ∣ x) : x=1681 ∨ x= -1681 := by
  obtain ⟨k,hk⟩ := d
  omega

private theorem local_case {x y r : ℤ} (nx : x≠0) (rb : r ≤ 280)
    (norm : x^2+y^2=2*6497*r) (dx : (1681:ℤ) ∣ x)
    (ds : (289:ℤ) ∣ x ∨ (289:ℤ) ∣ y) : False := by
  have hx := large_diag (diag_bound norm rb) nx dx
  have xval : x^2=1681^2 := by rcases hx with h|h <;> rw [h] <;> decide
  rcases ds with h | h
  · obtain ⟨k,hk⟩ := h
    omega
  obtain ⟨k,hk⟩ := h
  have dy := diag_bound (y:=x) (by simpa [add_comm] using norm) rb
  have kr : -6 ≤ k ∧ k ≤ 6 := by omega
  let j : Fin 13 := ⟨(k+6).toNat,by omega⟩
  have e : (j.val:ℤ)-6=k := by dsimp [j]; omega
  have d : (6497:ℤ) ∣ x^2+y^2 := ⟨2*r,by linear_combination norm⟩
  rw [xval,hk,←e] at d
  exact local_residues j d

/-- There are no diagonal pairs in the entire bounded domain. -/
theorem localized_diagonals {x y r : ℤ} (nx : x≠0) (ny : y≠0)
    (rmax : r^7 ≤ (6497:ℤ)^3*697^2) (norm : x^2+y^2=2*6497*r)
    (ds : (289:ℤ) ∣ x ∨ (289:ℤ) ∣ y)
    (dt : (1681:ℤ) ∣ x ∨ (1681:ℤ) ∣ y) : False := by
  have rb : r ≤ 280 := by
    by_contra! h
    have H : (281:ℤ) ≤ r := by omega
    have E := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 281) H 7
    have bad := E.trans rmax
    norm_num at bad
  rcases dt with h|h
  · exact local_case nx rb norm h ds
  · exact local_case ny rb (by simpa [add_comm] using norm) h ds.symm

private def conjugate (A : Row) : Row :=
  ⟨star A.z,A.n,A.prime,A.odd,(normZ_star _).trans A.norm⟩

private theorem primitive_single (A : Row) : EFEComposite.Primitive A.z ∧ normZ A.z=A.n := by
  refine ⟨?_,A.norm⟩
  simpa using FullPrime.primitive_gaussian_power A.prime A.odd A.norm 1

private theorem primitive_step {z : G} {m : ℕ} (a : EFEComposite.Primitive z ∧ normZ z=m)
    (B : Row) (k : ℕ) (cop : m.Coprime B.n) :
    EFEComposite.Primitive (z*B.z^k) ∧ normZ (z*B.z^k)=((m*B.n^k:ℕ):ℤ) := by
  refine ⟨EFEComposite.primitive_mul a.1 (FullPrime.primitive_gaussian_power B.prime B.odd B.norm k) ?_,?_⟩
  · rw [a.2,normZ_pow,B.norm]
    simpa only [Int.natAbs_natCast,Int.natAbs_pow] using Nat.Coprime.pow_right k cop
  · rw [normZ_mul,a.2,normZ_pow,B.norm]
    push_cast
    rfl

private theorem split_coprime (a b : Row) (ne : a.n≠b.n) : a.n.Coprime b.n :=
  (Nat.coprime_primes a.prime b.prime).mpr ne

private theorem odd_norm (a : Row) : Odd (a.n:ℤ) := by
  exact_mod_cast Nat.odd_iff.mpr a.odd

/-- This fibre is exhausted at every height of R and U and includes
all Gaussian orientations of the four fixed norms. -/
theorem localized_fibre {P Q R S T U : Row} {a b : ℤ}
    (pn : P.n=73) (qn : Q.n=89) (sn : S.n=17) (tn : T.n=41)
    (sep : ∀ i j : Fin 6, i≠j → (![P,Q,R,S,T,U] i).n ≠ (![P,Q,R,S,T,U] j).n)
    (h : Aligned P Q R S T U a b) : False := by
  let A := fun i j (ne : i≠j) => split_coprime (![P,Q,R,S,T,U] i) (![P,Q,R,S,T,U] j) (sep i j ne)
  have pq : P.n.Coprime Q.n := A 0 1 (by decide)
  have pr : P.n.Coprime R.n := A 0 2 (by decide)
  have qr : Q.n.Coprime R.n := A 1 2 (by decide)
  have ps : P.n.Coprime S.n := A 0 3 (by decide)
  have qs : Q.n.Coprime S.n := A 1 3 (by decide)
  have pt : P.n.Coprime T.n := A 0 4 (by decide)
  have qt : Q.n.Coprime T.n := A 1 4 (by decide)
  have st : S.n.Coprime T.n := A 3 4 (by decide)
  have pu : P.n.Coprime U.n := A 0 5 (by decide)
  have qu : Q.n.Coprime U.n := A 1 5 (by decide)
  have su : S.n.Coprime U.n := A 3 5 (by decide)
  have tu : T.n.Coprime U.n := A 4 5 (by decide)
  let G0 := mixedAB P.z Q.z R.z
  let H0 := mixedAC P.z Q.z S.z T.z U.z
  have pg1 := primitive_step (primitive_single P) Q 1 pq
  have pg : EFEComposite.Primitive G0 := by
    have hg : (P.n*Q.n).Coprime R.n := pr.mul_left qr
    simpa [mixedAB,G0,conjugate] using (primitive_step (by simpa using pg1) (conjugate R) 1 hg).1
  have ph1 : EFEComposite.Primitive (P.z*star Q.z) ∧ normZ (P.z*star Q.z)=(P.n*Q.n:ℕ) := by
    simpa [conjugate] using primitive_step (primitive_single P) (conjugate Q) 1 pq
  have ph2 := primitive_step ph1 S 1 (ps.mul_left qs)
  have ph3 : EFEComposite.Primitive (P.z*star Q.z*S.z*T.z) ∧
      normZ (P.z*star Q.z*S.z*T.z)=(P.n*Q.n*S.n*T.n:ℕ) := by
    simpa using primitive_step (by simpa using ph2) T 1 ((pt.mul_left qt).mul_left st)
  have ph : EFEComposite.Primitive H0 :=
    (primitive_step ph3 U 2 (((pu.mul_left qu).mul_left su).mul_left tu)).1
  have NG : normZ G0=(P.n:ℤ)*Q.n*R.n := by
    rw [show G0=mixedAB P.z Q.z R.z from rfl]
    simp [mixedAB,normZ_mul,normZ_star,P.norm,Q.norm,R.norm]
  have NH : normZ H0=(P.n:ℤ)*Q.n*S.n*T.n*(U.n:ℤ)^2 := by
    rw [show H0=mixedAC P.z Q.z S.z T.z U.z from rfl]
    simp [mixedAC,normZ_mul,normZ_star,normZ_pow,P.norm,Q.norm,S.norm,T.norm,U.norm]
  have og : Odd (normZ G0) := by rw [NG]; exact ((odd_norm P).mul (odd_norm Q)).mul (odd_norm R)
  have oh : Odd (normZ H0) := by
    rw [NH]
    exact ((((odd_norm P).mul (odd_norm Q)).mul (odd_norm S)).mul (odd_norm T)).mul ((odd_norm U).pow)
  have r2 : (2:ℤ) ≤ R.n := by exact_mod_cast R.prime.two_le
  have u2 : (2:ℤ) ≤ U.n := by exact_mod_cast U.prime.two_le
  have u4 : (4:ℤ) ≤ (U.n:ℤ)^2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) u2 2
  have lg : 1 < normZ G0 := by rw [NG,pn,qn]; norm_num; omega
  have lh : 1 < normZ H0 := by rw [NH,pn,qn,sn,tn]; norm_num; omega
  have getR := b_projection (sep 2 0 (by decide)) (sep 2 1 (by decide)) (sep 2 3 (by decide))
    (sep 2 4 (by decide)) (sep 2 5 (by decide)) h
  have getU := d_projection (sep 5 0 (by decide)) (sep 5 1 (by decide)) (sep 5 2 (by decide))
    (sep 5 3 (by decide)) (sep 5 4 (by decide)) h
  have rB := SixPrimeDoubledCorners.primitive_fourth_bound R ph oh lh getR
  have uB := SixPrimeDoubledCorners.primitive_fourth_bound U pg og lg getU
  have Rbound : (R.n:ℤ)^4 ≤ 6497*697*(U.n:ℤ)^2 := by
    rw [NH,pn,qn,sn,tn] at rB
    norm_num at rB ⊢
    exact rB
  have Ubound : (U.n:ℤ)^4 ≤ 6497*(R.n:ℤ) := by
    rw [NG,pn,qn] at uB
    norm_num at uB
    exact uB
  have maxR := norm_bounds (by decide : (0:ℤ)<6497) (by decide : (0:ℤ)<697)
    (by omega : (0:ℤ)<R.n) Rbound Ubound
  have getS := c_at_s (sep 3 0 (by decide)) (sep 3 1 (by decide)) (sep 3 2 (by decide))
    (sep 3 4 (by decide)) (sep 3 5 (by decide)) h
  have getT := c_at_t (sep 4 0 (by decide)) (sep 4 1 (by decide)) (sep 4 2 (by decide))
    (sep 4 3 (by decide)) (sep 4 5 (by decide)) h
  change (↑(S.n^2):ℤ) ∣ (G0^2).re at getS
  change (↑(T.n^2):ℤ) ∣ (G0^2).re at getT
  have ls := real_lines S.prime S.odd pg (by simpa only [Nat.cast_pow] using getS)
  have lt := real_lines T.prime T.odd pg (by simpa only [Nat.cast_pow] using getT)
  rw [sn] at ls
  rw [tn] at lt
  norm_num at ls lt
  have sq : G0.re^2+G0.im^2=6497*(R.n:ℤ) := by
    change normZ G0=_
    rw [NG,pn,qn]
    norm_num
  have sumSq : (G0.re+G0.im)^2+(G0.re-G0.im)^2=2*6497*(R.n:ℤ) := by
    linear_combination 2*sq
  obtain ⟨k,hk⟩ := og
  change G0.re^2+G0.im^2=2*k+1 at hk
  have nz₁ : G0.re+G0.im≠0 := by
    intro hz
    have he : G0.im= -G0.re := by omega
    rw [he] at hk
    have E : 2*G0.re^2=2*k+1 := by linear_combination hk
    omega
  have nz₂ : G0.re-G0.im≠0 := by
    intro hz
    have he : G0.im=G0.re := by omega
    rw [he] at hk
    have E : 2*G0.re^2=2*k+1 := by linear_combination hk
    omega
  exact localized_diagonals nz₁ nz₂ maxR sumSq ls lt

def rowTypes : Fin 6 → Fin 4 → ℤ :=
  ![![0,1,-1,1],![0,1,1,-1],![1,0,1,1],![1,1,0,1],![1,1,0,-1],![1,1,-1,0]]

theorem distinct_row_types : ∀ i j : Fin 6, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

theorem full_rank_minor :
    (!![0,1,-1,1;0,1,1,-1;1,1,0,1;1,1,0,-1]:Matrix (Fin 4) (Fin 4) ℤ).det= -4 := by
  decide +kernel

def coeff (P Q S T : G) : Fin 4 → G :=
  ![((P*star P)*(Q*star Q))^2*S^4*T^4,
    P^4*Q^4*S^4*T^4,
    (star P)^4*Q^4*((S*star S)*(T*star T))^2,
    -(P^4*(star Q)^4*S^4*(star T)^4)]

def words (P Q S T Z W : G) (K L : ℤ) : Fin 4 → G :=
  ![W*coeff P Q S T 0*Z, W*coeff P Q S T 1*(K:G),
    star W*coeff P Q S T 2*Z, (L:G)*coeff P Q S T 3*Z]

private theorem scale_norm (S : G) : (normZ S : G)=S*star S := by
  change (⟨normZ S,0⟩ : G)=S*star S
  ext <;> simp [normZ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

theorem projected_word (P Q R S T U : G) (j : Fin 4) :
    projected P Q R S T U j =
      (words P Q S T (R^4) (U^4) (normZ R^2) (normZ U^2) j).im := by
  have N (A : G) : ((normZ A^2 : ℤ):G)=(A*star A)^2 := by rw [Int.cast_pow,scale_norm]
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

def sectionResidual (P Q S T Z : G) (K : ℤ) : ℤ :=
  let A := coeff P Q S T 0*Z
  let B := (⟨K,0⟩:G)*coeff P Q S T 1
  let C := coeff P Q S T 2*Z
  let D := coeff P Q S T 3*Z
  let F := -star C-A-B
  let H := A-B
  (star F*H).im^2-normZ F*D.im^2

/-- Eliminate the direction of U from the two exact physical equations. -/
theorem section_needed {P Q R S T U : G} {a b : ℤ} (hU : U≠0)
    (h : ∀ j, projected P Q R S T U j=directions a b j) :
    sectionResidual P Q S T (R^4) (normZ R^2)=0 := by
  let Z := R^4
  let W := U^4
  let K := normZ R^2
  let L := normZ U^2
  let A := coeff P Q S T 0*Z
  let B := (⟨K,0⟩:G)*coeff P Q S T 1
  let C := coeff P Q S T 2*Z
  let D := coeff P Q S T 3*Z
  let F := -star C-A-B
  let H := A-B
  have E i := (projected_word P Q R S T U i).symm.trans (h i)
  have ea : (W*A).im=a := by simpa [words,Z,W,K,L,A,mul_assoc,directions] using E 0
  have eb : (W*B).im=b := by
    have e := E 1
    change (W*coeff P Q S T 1*(⟨K,0⟩:G)).im=b at e
    rw [show W*B=W*coeff P Q S T 1*(⟨K,0⟩:G) by dsimp [B]; ring]
    exact e
  have ec : (star W*C).im=a+b := by simpa [words,Z,W,K,L,C,mul_assoc,directions] using E 2
  have ed : ((L:G)*D).im=a-b := by simpa [words,Z,W,K,L,D,mul_assoc,directions] using E 3
  have cstar : (W*(-star C)).im=(star W*C).im := by
    simp [Zsqrtd.im_mul,Zsqrtd.im_neg,Zsqrtd.re_star,Zsqrtd.im_star] <;> ring
  have hF : (W*F).im=0 := by
    change (W*(-star C-A-B)).im=0
    rw [mul_sub,mul_sub,Zsqrtd.im_sub,Zsqrtd.im_sub,cstar,ec,ea,eb] <;> ring
  have C' : ((L:G)*D).im=L*D.im := by
    change ((⟨L,0⟩:G)*D).im=_
    simp [Zsqrtd.im_mul]
  have hH : (W*H).im=L*D.im := by
    change (W*(A-B)).im=L*D.im
    rw [mul_sub,Zsqrtd.im_sub,ea,eb,←C',ed]
  have hN : normZ W=L^2 := by unfold W L; rw [normZ_pow]; ring
  exact section_identity hF hH hN (pow_ne_zero 2 (norm_nonzero U hU))

def base : G := ⟨3,2⟩
def ctrlP : G := (star base)^3
def ctrlQ : G := star base
def ctrlR : G := (star base)^2
def ctrlS : G := base
def ctrlT : G := star base
def ctrlU : G := base^2
def ctrlB : ℤ := projected ctrlP ctrlQ ctrlR ctrlS ctrlT ctrlU 1
def ctrlGrid : Fin 3 → Fin 3 → ℤ := grid (13^20) 0 ctrlB
def roots : Fin 3 → Fin 3 → ℤ :=
  ![![169,1,239],![239,169,1],![1,239,169]]

theorem control_aligned : ∀ i,
    projected ctrlP ctrlQ ctrlR ctrlS ctrlT ctrlU i=directions 0 ctrlB i := by
  decide +kernel

theorem control_grid :
    (∀ i j, 0 < roots i j ∧ (13^8*roots i j)^2=ctrlGrid i j) ∧
    Lines ctrlGrid (3*13^20) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

def localErrors : ℤ × ℤ :=
  let v := projected ⟨2,1⟩ ⟨7538,-475⟩ ⟨5,2⟩ ⟨4,1⟩ ⟨5,4⟩ ⟨2950,-2307⟩
  (v 2-v 0-v 1,v 3-v 0+v 1)

theorem local_control :
    (5*17*41:ℤ)^2 ∣ localErrors.1 ∧ (5*17*41:ℤ)^2 ∣ localErrors.2 ∧
    (¬ (57047069:ℤ)^2 ∣ localErrors.1 ∨ ¬ (57047069:ℤ)^2 ∣ localErrors.2) := by
  decide +kernel

def fullLocalErrors : ℤ × ℤ :=
  let v := projected ⟨2,1⟩ ⟨5,2⟩ ⟨387031,-264010⟩ ⟨4,1⟩ ⟨5,4⟩ ⟨299352,9845⟩
  (v 2-v 0-v 1,v 3-v 0+v 1)

/-- Both mixed CRT modules hold for the same six oriented blocks. -/
theorem full_local_control :
    (5*29*17*41:ℤ)^2 ∣ fullLocalErrors.1 ∧
    (5*29*17*41:ℤ)^2 ∣ fullLocalErrors.2 ∧ fullLocalErrors.1≠0 ∧ fullLocalErrors.2≠0 := by
  decide +kernel

#print axioms full_local_control
#print axioms section_needed
#print axioms c_physical
#print axioms c_at_s
#print axioms c_at_t
#print axioms b_projection
#print axioms d_projection
#print axioms real_lines
#print axioms q_elimination
#print axioms norm_bounds
#print axioms localized_diagonals
#print axioms localized_fibre
#print axioms control_aligned
#print axioms control_grid
#print axioms local_control
#print axioms distinct_row_types
#print axioms full_rank_minor

end MagicSquareCenter.Witness.SixPrimeMixedDouble
