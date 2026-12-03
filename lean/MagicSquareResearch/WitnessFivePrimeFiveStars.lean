import MagicSquareResearch.WitnessFivePrimeFourStars

/-! Two independent balanced rows in one physical corner. -/

namespace MagicSquareCenter.Witness.FivePrimeFiveStars

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (signedG)

abbrev Row := FivePrimeThreeStars.Row

private theorem units_for (a b : Row) (ne : a.n≠b.n) (f : G →+* ZMod (a.n^2)) :
    IsUnit (f b.z) ∧ IsUnit (f (star b.z)) := norm_units a.prime b.prime ne b.norm f

def raw (P Q R S T : G) : Fin 4 → G :=
  ![(P*star P)*(Q*star Q)*R^2*S^2*T^2,
    P^2*Q^2*(R*star R)*(star S)^2*T^2,
    P^2*(star Q)^2*R^2*(S*star S)*(star T)^2,
    (star P)^2*Q^2*R^2*S^2*(T*star T)]

def projectionSign : Fin 4 → Bool := ![true,true,true,false]

def projected (P Q R S T : G) (j : Fin 4) :=
  (signedG (projectionSign j) ((raw P Q R S T j)^2)).im

def Aligned (P Q R S T : Row) (a b : ℤ) : Prop :=
  ∀ j, projected P.z Q.z R.z S.z T.z j=directions a b j

private theorem diff_layout {P Q R S T : Row} {a b : ℤ}
    (h : Aligned P Q R S T a b) {M : Type*} [CommRing M] (f : G →+* M) :
    diff f (raw P.z Q.z R.z S.z T.z 2)=
      diff f (raw P.z Q.z R.z S.z T.z 0)+diff f (raw P.z Q.z R.z S.z T.z 1) ∧
    -diff f (raw P.z Q.z R.z S.z T.z 3)=
      diff f (raw P.z Q.z R.z S.z T.z 0)-diff f (raw P.z Q.z R.z S.z T.z 1) := by
  have ha : offset (raw P.z Q.z R.z S.z T.z 0)=a := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 0
  have hb : offset (raw P.z Q.z R.z S.z T.z 1)=b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 1
  have hc : offset (raw P.z Q.z R.z S.z T.z 2)=a+b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 2
  have hd : -offset (raw P.z Q.z R.z S.z T.z 3)=a-b := by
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

private theorem real_divides (a : Row) (f : G →+* ZMod (a.n^2)) (w : G)
    (h : f w= -f (star w)) : (↑(a.n^2):ℤ) ∣ w.re := by
  have e : w+star w=(2:G)*(w.re:ℤ) := by
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  have eq := congrArg f e
  simp only [map_add,map_mul,map_ofNat,map_intCast,h,neg_add_cancel] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((isUnit_two a).mul_right_inj.mp (by simpa using eq.symm))
/-- The second physical equation at the other corner inverts one
Gaussian diagonal without using the remaining row S. -/
theorem inverse_norm {P Q R S T : Row} {a b : ℤ}
    (rp : R.n≠P.n) (rq : R.n≠Q.n) (rs : R.n≠S.n) (rt : R.n≠T.n)
    (h : Aligned P Q R S T a b) :
    (↑(R.n^2):ℤ) ∣ ((star P.z*Q.z*star T.z)^2).re := by
  obtain ⟨⟨f,kill,uR⟩⟩ := component R.prime R.odd R.norm
  have kill4 : f R.z^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw P.z Q.z R.z S.z T.z 1)=0 := by
    simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := (diff_layout h f).2
  rw [Z,sub_zero] at L
  let W := (star P.z*Q.z*star T.z)^2
  let K := f P.z^2*f (star Q.z)^2*f (star T.z)^2*f (star R.z)^4*f (star S.z)^4
  have uK : IsUnit K :=
    (((((units_for R P rp f).1.pow 2).mul ((units_for R Q rq f).2.pow 2)).mul
          ((units_for R T rt f).2.pow 2)).mul (uR.pow 4)).mul ((units_for R S rs f).2.pow 4)
  have A0 : diff f (raw P.z Q.z R.z S.z T.z 0)= -(f W*K) := by
    simp [raw,W,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have D3 : diff f (raw P.z Q.z R.z S.z T.z 3)= -(f (star W)*K) := by
    simp [raw,W,diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [A0,D3] at L
  apply real_divides R f _
  apply uK.mul_left_inj.mp
  linear_combination L

theorem first_corner_targets {A : Type*} [CommRing A] {Y B C D : A}
    (uB : IsUnit B) (uC : IsUnit C)
    (c : Y^2*C*D^2=B*C^2) (d : -Y^2*B^2*C^2*D=B*C^2) :
    C*B=Y^2*D^2 ∧ Y^2*B*D= -1 := by
  constructor
  · apply uC.mul_left_inj.mp
    linear_combination -c
  · apply (uB.mul (uC.pow 2)).mul_left_inj.mp
    linear_combination -d

theorem second_corner_targets {A : Type*} [CommRing A] {X B C D : A}
    (uX : IsUnit X) (uB : IsUnit B) (uC : IsUnit C)
    (c : X^2*B^2*C= -B*C^2) (d : X^2*D=B*C^2) :
    C= -X^2*B ∧ D=X^2*B^3 := by
  have E : C= -X^2*B := by
    apply (uB.mul uC).mul_left_inj.mp
    linear_combination c
  refine ⟨E,(uX.pow 2).mul_left_inj.mp ?_⟩
  rw [E] at d
  linear_combination d

def rowTypes : Fin 5 → Fin 4 → ℤ :=
  ![![0,1,1,-1],![0,1,-1,1],![1,0,1,1],![1,-1,0,1],![1,1,-1,0]]

theorem distinct_row_types : ∀ i j : Fin 5, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

theorem full_rank_minor :
    (!![0,1,1,-1;0,1,-1,1;1,0,1,1;1,-1,0,1]:Matrix (Fin 4) (Fin 4) ℤ).det=2 := by
  decide +kernel

theorem no_corner_cycle {m r s : ℤ} (hm : 0 < m) (hr : 0 < r) (hs : 0 < s)
    (a : m^2 < r*s) (b : r^2 < m*s) (c : s^2 < m*r) : False := by
  have ab := (mul_lt_mul_of_pos_right a (show 0 < r^2 by positivity)).trans
    (mul_lt_mul_of_pos_left b (show 0 < r*s by positivity))
  have abc := (mul_lt_mul_of_pos_right ab (show 0 < s^2 by positivity)).trans
    (mul_lt_mul_of_pos_left c (show 0 < r*s*(m*s) by positivity))
  nlinarith only [abc]

private theorem cancel_bound {a b k : ℤ} (hk : 0 < k) (h : k*a ≤ k*b) : a ≤ b := by
  by_contra! h'
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' hk)

theorem no_matched_corner_arithmetic {m r s t : ℤ}
    (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (a : m^4 < r*s*t^2) (b : r^4 < m*s*t^2)
    (c : s^4 ≤ m*r*t^2) (d : t^4 ≤ m*r*s^2) : False := by
  have B : s^2 ≤ m*r ∧ t^2 ≤ m*r := by
    rcases le_total (s^2) (t^2) with h|h
    · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ m*r by positivity)
      have V : t^2 ≤ m*r := cancel_bound (show 0 < t^2 by positivity) (by nlinarith only [d,h'])
      exact ⟨h.trans V,V⟩
    · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ m*r by positivity)
      have V : s^2 ≤ m*r := cancel_bound (show 0 < s^2 by positivity) (by nlinarith only [c,h'])
      exact ⟨V,h.trans V⟩
  have v := mul_le_mul B.2 B.2 (sq_nonneg t) (show 0 ≤ m*r by positivity)
  have w := mul_le_mul B.1 v (by positivity) (show 0 ≤ m*r by positivity)
  have A := (mul_lt_mul_of_pos_right a (show 0 < r^4 by positivity)).trans
    (mul_lt_mul_of_pos_left b (show 0 < r*s*t^2 by positivity))
  have U := mul_le_mul_of_nonneg_left w (show 0 ≤ m*r by positivity)
  nlinarith only [A,U]

/-- Bounds for the reconstruction of T when the norm of P is fixed. -/
theorem inverse_bounds {p q r s t : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (rr : r^4 ≤ 2*(p*q)*t) (qq : q^4 ≤ p^2*r^3*t)
    (ss : s^4 ≤ (p*q)*r*t^2) (tt : t^4 ≤ (p*q)*r*s^2) :
    t^2 ≤ p*q*r ∧ r^7 ≤ 4*(p*q)^3 ∧ q^4 ≤ 4*p^8 := by
  have B : t^2 ≤ p*q*r := by
    rcases le_total (s^2) (t^2) with h|h
    · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ p*q*r by positivity)
      exact cancel_bound (show 0 < t^2 by positivity) (by nlinarith only [tt,h'])
    · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ p*q*r by positivity)
      have V : s^2 ≤ p*q*r := cancel_bound (show 0 < s^2 by positivity) (by nlinarith only [ss,h'])
      exact h.trans V
  have D : r^7 ≤ 4*(p*q)^3 := by
    apply cancel_bound (k:=r) hr
    have H := mul_le_mul rr rr (by positivity : 0 ≤ r^4) (by positivity : 0 ≤ 2*(p*q)*t)
    have J := mul_le_mul_of_nonneg_left B (show 0 ≤ 4*(p*q)^2 by positivity)
    nlinarith only [H,J]
  refine ⟨B,D,cancel_bound (k:=q^4) (by positivity) ?_⟩
  have H := mul_le_mul qq qq (by positivity : 0 ≤ q^4) (by positivity : 0 ≤ p^2*r^3*t)
  have J := mul_le_mul_of_nonneg_left B (show 0 ≤ p^4*r^6 by positivity)
  have L := mul_le_mul_of_nonneg_left D (show 0 ≤ p^5*q by positivity)
  nlinarith only [H,J,L]

theorem excluded_five_by_bounds {q r : ℕ} (rq : r.Prime) (split : r%4=1) (dist : r≠5)
    (bq : (q:ℤ)^4 ≤ 4*(5:ℤ)^8) (br : (r:ℤ)^7 ≤ 4*(5*(q:ℤ))^3) :
    False := by
  have q35 : q ≤ 35 := by
    by_contra! h
    have H : (36:ℤ) ≤ q := by exact_mod_cast h
    have E := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 36) H 4
    have bad := E.trans bq
    norm_num at bad
  have r12 : r ≤ 12 := by
    by_contra! h
    have L : (13:ℤ) ≤ r := by exact_mod_cast h
    have q0 : (0:ℤ) ≤ q := by positivity
    have U : (q:ℤ) ≤ 35 := by exact_mod_cast q35
    have V : (5:ℤ)*q ≤ 175 := by omega
    have V' := pow_le_pow_left₀ (by positivity : 0 ≤ (5:ℤ)*q) V 3
    have E := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 13) L 7
    have bad : (13:ℤ)^7 ≤ 4*175^3 := E.trans (br.trans (mul_le_mul_of_nonneg_left V' (by decide)))
    norm_num at bad
  have cases' : r=1 ∨ r=5 ∨ r=9 := by omega
  rcases cases' with h|h|h
  · rw [h] at rq
    norm_num at rq
  · exact dist h
  · rw [h] at rq
    norm_num at rq

def coeff (P Q R : G) : Fin 4 → G :=
  ![((P*star P)*(Q*star Q))^2*R^4,
    P^4*Q^4*(R*star R)^2,
    P^4*(star Q)^4*R^4,
    -((star P)^4*Q^4*R^4)]

def words (P Q R Z W : G) (K L : ℤ) : Fin 4 → G :=
  ![W*coeff P Q R 0*Z, W*coeff P Q R 1*star Z,
    star W*coeff P Q R 2*(K:G), (L:G)*coeff P Q R 3*Z]

private theorem scale_norm (S : G) : (normZ S : G)=S*star S := by
  change (⟨normZ S,0⟩ : G)=S*star S
  ext <;> simp [normZ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

theorem projected_word (P Q R S T : G) (j : Fin 4) :
    projected P Q R S T j =
      (words P Q R (S^4) (T^4) (normZ S^2) (normZ T^2) j).im := by
  have N (U : G) : ((normZ U^2 : ℤ):G)=(U*star U)^2 := by rw [Int.cast_pow,scale_norm]
  apply congrArg Zsqrtd.im
  fin_cases j <;> simp [projectionSign,signedG,raw,words,coeff,N,mul_pow,←pow_mul,star_pow] <;> ring

def sectionAt {M : Type*} [CommRing M] (a b c d : M × M) (x y K : M) : M :=
  let ax := a.1*x-a.2*y
  let ay := a.2*x+a.1*y
  let bx := b.1*x+b.2*y
  let by' := b.2*x-b.1*y
  let fx := -c.1*K-ax-bx
  let fy := c.2*K-ay-by'
  let j := d.2*x+d.1*y
  (fx*(ay-by')-fy*(ax-bx))^2-(fx^2+fy^2)*j^2

def sectionPolynomial (P Q R : G) (x y K : ℤ) : ℤ :=
  let a := fun i => ((coeff P Q R i).re,(coeff P Q R i).im)
  sectionAt (a 0) (a 1) (a 2) (a 3) x y K

theorem homogeneous {M : Type*} [CommRing M] (a b c d : M × M) (x y K : M) :
    sectionAt a b c d (K*x) (K*y) K = K^4*sectionAt a b c d x y 1 := by
  unfold sectionAt
  ring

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

theorem section_needed {P Q R S T : G} {a b : ℤ} (hT : T≠0)
    (h : ∀ j, projected P Q R S T j=directions a b j) :
    sectionPolynomial P Q R (S^4).re (S^4).im (normZ S^2)=0 := by
  let Z := S^4
  let W := T^4
  let K := normZ S^2
  let L := normZ T^2
  let A := coeff P Q R 0*Z
  let B := coeff P Q R 1*star Z
  let C := (⟨K,0⟩:G)*coeff P Q R 2
  let D := coeff P Q R 3*Z
  let F := -star C-A-B
  let H := A-B
  have E i := (projected_word P Q R S T i).symm.trans (h i)
  have ea : (W*A).im=a := by simpa [words,Z,W,K,L,A,mul_assoc,directions] using E 0
  have eb : (W*B).im=b := by simpa [words,Z,W,K,L,B,mul_assoc,directions] using E 1
  have ec : (star W*C).im=a+b := by
    have e := E 2
    change (star W*coeff P Q R 2*(⟨K,0⟩:G)).im=a+b at e
    rw [show star W*C=star W*coeff P Q R 2*(⟨K,0⟩:G) by dsimp [C]; ring]
    exact e
  have ed : ((L:G)*D).im=a-b := by simpa [words,Z,W,K,L,D,mul_assoc,directions] using E 3
  have cstar : (W*(-star C)).im=(star W*C).im := by
    simp [Zsqrtd.im_mul,Zsqrtd.im_neg,Zsqrtd.re_neg,Zsqrtd.re_star,Zsqrtd.im_star] <;> ring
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
  have E' := section_identity hF hH hN (pow_ne_zero 2 (norm_nonzero T hT))
  convert E' using 1
  change sectionPolynomial P Q R Z.re Z.im K=_
  simp [sectionPolynomial,sectionAt,F,H,A,B,C,D,normZ,Zsqrtd.re_mul,Zsqrtd.im_mul,
    Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_neg,Zsqrtd.im_neg,Zsqrtd.re_star,Zsqrtd.im_star] <;> ring

def base : G := ⟨3,2⟩
def ctrlP : G := star base
def ctrlQ : G := (star base)^3
def ctrlR : G := (star base)^4
def ctrlS : G := base^2
def ctrlT : G := base^2
def ctrlB : ℤ := projected ctrlP ctrlQ ctrlR ctrlS ctrlT 1
def ctrlGrid : Fin 3 → Fin 3 → ℤ := grid (13^24) 0 ctrlB
def roots : Fin 3 → Fin 3 → ℤ :=
  ![![28561,28799,28321],![28321,28561,28799],![28799,28321,28561]]

theorem control_aligned : ∀ i,
    projected ctrlP ctrlQ ctrlR ctrlS ctrlT i=directions 0 ctrlB i := by
  decide +kernel

theorem control_grid :
    (∀ i j, 0 < roots i j ∧ (13^8*roots i j)^2=ctrlGrid i j) ∧
    Lines ctrlGrid (3*13^24) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

def sampleP : G := ⟨2,1⟩
def sampleQ : G := ⟨3,2⟩
def sampleR : G := ⟨11,4⟩

def sampleCoeff (i : Fin 4) : ZMod 23 × ZMod 23 :=
  let c := coeff sampleP sampleQ sampleR i
  (c.re,c.im)

theorem sample_residues : ∀ x y : Fin 23,
    (x.val : ZMod 23)^2+(y.val : ZMod 23)^2=1 →
    sectionAt (sampleCoeff 0) (sampleCoeff 1) (sampleCoeff 2) (sampleCoeff 3)
      (x.val : ZMod 23) (y.val : ZMod 23) 1≠0 := by
  decide +kernel

/-- This fibre is impossible for all nonzero T and for all S whose
norm is a unit modulo 23. -/
theorem sample_excluded {S T : G} {a b : ℤ} (hT : T≠0)
    (hS : (normZ S : ZMod 23)≠0)
    (h : ∀ j, projected sampleP sampleQ sampleR S T j=directions a b j) : False := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  let Z := S^4
  let K : ZMod 23 := (normZ S : ZMod 23)^2
  have nz : K≠0 := pow_ne_zero 2 hS
  let x : ZMod 23 := (Z.re:ZMod 23)/K
  let y : ZMod 23 := (Z.im:ZMod 23)/K
  have hx : K*x=(Z.re:ZMod 23) := by dsimp only [x]; rw [mul_comm,div_mul_cancel₀ _ nz]
  have hy : K*y=(Z.im:ZMod 23) := by dsimp only [y]; rw [mul_comm,div_mul_cancel₀ _ nz]
  have E : Z.re^2+Z.im^2=(normZ S^2)^2 := by
    change normZ (S^4)=_
    rw [normZ_pow]
    ring
  have E' : (Z.re:ZMod 23)^2+(Z.im:ZMod 23)^2=K^2 := by
    simpa only [K,Int.cast_add,Int.cast_pow] using congrArg (fun z : ℤ => (z:ZMod 23)) E
  have circ : x^2+y^2=1 := by
    rw [←hx,←hy,mul_pow,mul_pow,←mul_add] at E'
    exact mul_left_cancel₀ (pow_ne_zero 2 nz) (by simpa using E')
  have L := section_needed hT h
  have LM : sectionAt (sampleCoeff 0) (sampleCoeff 1) (sampleCoeff 2) (sampleCoeff 3)
      (Z.re:ZMod 23) (Z.im:ZMod 23) K=0 := by
    simpa [sectionPolynomial,sectionAt,sampleCoeff,K,Z] using congrArg (fun z : ℤ => (z:ZMod 23)) L
  rw [←hx,←hy,homogeneous] at LM
  have v := (mul_eq_zero.mp LM).resolve_left (pow_ne_zero 4 nz)
  have no := sample_residues ⟨x.val, x.val_lt⟩ ⟨y.val,y.val_lt⟩
  have no' : x^2+y^2=1 → sectionAt (sampleCoeff 0) (sampleCoeff 1) (sampleCoeff 2) (sampleCoeff 3)
      x y 1≠0 := by simpa only [ZMod.natCast_zmod_val] using no
  exact no' circ v

theorem sample_excluded_split_prime {S T : G} {s : ℕ} {a b : ℤ} (hT : T≠0)
    (hs : s.Prime) (split : s%4=1) (norm : normZ S=s)
    (h : ∀ j, projected sampleP sampleQ sampleR S T j=directions a b j) : False := by
  apply sample_excluded hT _ h
  intro hn
  have dvd : (23:ℤ) ∣ (s:ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa [norm] using hn)
  have dvs : 23∣s := by exact_mod_cast dvd
  rcases (Nat.dvd_prime hs).mp dvs with h'|h'
  · omega
  · omega

#print axioms sample_excluded_split_prime
#print axioms inverse_norm
#print axioms first_corner_targets
#print axioms second_corner_targets
#print axioms distinct_row_types
#print axioms full_rank_minor
#print axioms no_corner_cycle
#print axioms no_matched_corner_arithmetic
#print axioms inverse_bounds
#print axioms excluded_five_by_bounds
#print axioms section_needed
#print axioms control_aligned
#print axioms control_grid

end MagicSquareCenter.Witness.FivePrimeFiveStars
