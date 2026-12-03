import MagicSquareResearch.WitnessOneStarRankFour
import MagicSquareResearch.ThreePrimeLayoutContent

/-! A shared odd-interior corner with four split prime factors. -/
namespace MagicSquareCenter.Witness.FourPrimeSharedColumn

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area)
open ResidualFourBlock (determinant errors determinant_needed)

private def oddBlock (P : G) := P^3*star P

def raw (P Q R S : G) : Fin 4 → G :=
  ![oddBlock P*oddBlock Q*R^2*S^2, (star P)^4*(star Q)^4*R^2*S^2,
    (star P)^4*(star Q)^4*(star R)^2*S^2, P^4*(star Q)^4*R^2*S^2]

private theorem oddBlock_dvd {p : ℕ} {P : G} (N : normZ P=p) {j : ℕ}
    (h : j=1 ∨ j=3) : (p:G) ∣ Physical.block P 4 j := by
  have E : (p:G)=P*star P := by
    rw [←Int.cast_natCast,←N,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  rw [E]
  rcases h with rfl|rfl
  · exact ⟨(star P)^2, by norm_num [Physical.block]; ring⟩
  · exact ⟨P^2, by norm_num [Physical.block]; ring⟩

/-- Either odd index contributes its own norm in the shared word, for any
physical column and any other Gaussian factors. -/
theorem shared_offset_dvd {p q : ℕ} {P Q W : G} {j k : ℕ}
    (NP : normZ P=p) (NQ : normZ Q=q) (jodd : j=1 ∨ j=3) (kodd : k=1 ∨ k=3) :
    ((p:ℤ)*(q:ℤ))^2 ∣ offset (Physical.block P 4 j*Physical.block Q 4 k*W) := by
  have D := dvd_mul_of_dvd_left (mul_dvd_mul (oddBlock_dvd NP jodd) (oddBlock_dvd NQ kodd)) W
  simpa only [Nat.cast_mul] using (FullPrime.rational_square_divides_offset (q:=p*q)
    (by simpa only [Nat.cast_mul] using D))

private theorem aligned_diff {P Q R S : G} {a b : ℤ}
    (h : ∀ j, offset (raw P Q R S j)=directions a b j)
    {A : Type*} [CommRing A] (f : G →+* A) :
    diff f (raw P Q R S 2) = diff f (raw P Q R S 0)+diff f (raw P Q R S 1) ∧
    diff f (raw P Q R S 3) = diff f (raw P Q R S 0)-diff f (raw P Q R S 1) := by
  simp [diff_eq,h,directions,mul_add,mul_sub]

private theorem component_coords {l : ℕ} (hl : l.Prime) (odd : l%2=1)
    (f : G →+* ZMod (l^2)) (w : G) :
    (f w=f (star w) → (↑(l^2):ℤ) ∣ w.im) ∧
    (f w= -f (star w) → (↑(l^2):ℤ) ∣ w.re) := by
  have two : IsUnit (2 : ZMod (l^2)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hl (d:=2) (by decide) (a:=2)).2
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    have := hl.two_le
    omega
  let I : G := ⟨0,1⟩
  have II : I * (-I) = 1 := by decide
  have fi : IsUnit (f I) := IsUnit.of_mul_eq_one (f (-I))
    (by simpa only [map_mul,map_one] using congrArg f II)
  constructor
  · intro h
    have e : w-star w=(2:G)*I*(w.im:ℤ) := by
      ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
    have eq := congrArg f e
    simp only [map_sub,map_mul,map_ofNat,map_intCast,h,sub_self] at eq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      ((two.mul fi).mul_right_inj.mp (by simpa using eq.symm))
  · intro h
    have e : w+star w=(2:G)*(w.re:ℤ) := by
      ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
    have eq := congrArg f e
    simp only [map_add,map_mul,map_ofNat,map_intCast,h,neg_add_cancel] at eq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (two.mul_right_inj.mp (by simpa using eq.symm))

private theorem component_corner {l : ℕ} {P Q R S : G}
    (f : G →+* ZMod (l^2)) (kill : f P^2=0 ∨ f Q^2=0) :
    diff f (raw P Q R S 0)=0 := by
  rw [diff, show raw P Q R S 0=oddBlock P*oddBlock Q*R^2*S^2 from rfl]
  simp only [oddBlock,star_mul,star_star,star_pow,map_mul,map_pow,mul_pow,←pow_mul]
  rcases kill with h|h
  · have H : f P^6=0 := by rw [show 6=2*3 by decide,pow_mul,h,zero_pow (by decide)]
    simp [H,h]
  · have H : f Q^6=0 := by rw [show 6=2*3 by decide,pow_mul,h,zero_pow (by decide)]
    simp [H,h]

/-- At the shared Q corner, alignment forces q² to divide Re(P⁸). -/
theorem shared_q_real_dvd {q r s : ℕ} {P Q R S : G} {a b : ℤ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (oddq : q%2=1)
    (qr : q≠r) (qs : q≠s)
    (NQ : normZ Q=q) (NR : normZ R=r) (NS : normZ S=s)
    (h : ∀ j, offset (raw P Q R S j)=directions a b j) :
    (↑(q^2):ℤ) ∣ (P^8).re := by
  obtain ⟨⟨f,kill,uQ⟩⟩ := component hq oddq NQ
  have kill8 : f Q^8=0 := by rw [show 8=2*4 by decide,pow_mul,kill,zero_pow (by decide)]
  let K := f (star Q)^8 * f R^4 * f S^4
  have uK : IsUnit K :=
    ((uQ.pow 8).mul ((norm_units hq hr qr NR f).1.pow 4)).mul
      ((norm_units hq hs qs NS f).1.pow 4)
  have both := (aligned_diff h f).2
  rw [component_corner f (Or.inr kill),zero_sub] at both
  have B : diff f (raw P Q R S 1)=f (star P)^8*K := by
    change diff f ((star P)^4*(star Q)^4*R^2*S^2)=_
    simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul]
    simp [kill8,K]
    ring
  have D : diff f (raw P Q R S 3)=f P^8*K := by
    change diff f (P^4*(star Q)^4*R^2*S^2)=_
    simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul]
    simp [kill8,K]
    ring
  rw [B,D] at both
  apply (component_coords hq oddq f (P^8)).2
  simpa only [map_pow,star_pow] using
    uK.mul_left_inj.mp (by simpa only [neg_mul] using both :
      f P^8*K=(-(f (star P)^8))*K)

/-- The repeated R sign in the corner and the flipped R sign in the first
edge force both p² and q² to divide Im(R⁴). -/
theorem shared_r_im_dvd {p q s : ℕ} {P Q R S : G} {a b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (op : p%2=1) (oq : q%2=1)
    (pq : p≠q) (ps : p≠s) (qs : q≠s)
    (NP : normZ P=p) (NQ : normZ Q=q) (NS : normZ S=s)
    (h : ∀ j, offset (raw P Q R S j)=directions a b j) :
    ((↑(p^2):ℤ) ∣ (R^4).im) ∧ ((↑(q^2):ℤ) ∣ (R^4).im) := by
  have aux {l : ℕ} (hl : l.Prime) (ol : l%2=1) (ls : l≠s)
      (f : G →+* ZMod (l^2)) (kill : f P^2=0 ∨ f Q^2=0)
      (uP : IsUnit (f (star P))) (uQ : IsUnit (f (star Q))) :
      (↑(l^2):ℤ) ∣ (R^4).im := by
    have kill8 : f P^8=0 ∨ f Q^8=0 := by
      have raise (z : ZMod (l^2)) (h : z^2=0) : z^8=0 := by
        rw [show 8=2*4 by decide,pow_mul,h,zero_pow (by decide)]
      exact kill.imp (raise (f P)) (raise (f Q))
    let K := f (star P)^8 * f (star Q)^8 * f S^4
    have uK : IsUnit K := ((uP.pow 8).mul (uQ.pow 8)).mul ((norm_units hl hs ls NS f).1.pow 4)
    have eq := (aligned_diff h f).1
    rw [component_corner f kill,zero_add] at eq
    have B : diff f (raw P Q R S 1)=K*f R^4 := by
      change diff f ((star P)^4*(star Q)^4*R^2*S^2)=_
      simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul]
      rcases kill8 with z|z <;> simp [z,K] <;> ring
    have C : diff f (raw P Q R S 2)=K*f (star R)^4 := by
      change diff f ((star P)^4*(star Q)^4*(star R)^2*S^2)=_
      simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul]
      rcases kill8 with z|z <;> simp [z,K] <;> ring
    rw [B,C] at eq
    exact (component_coords hl ol f (R^4)).1
      (by simpa only [map_pow,star_pow] using (uK.mul_right_inj.mp eq).symm)
  obtain ⟨⟨fp,kp,up⟩⟩ := component hp op NP
  obtain ⟨⟨fq,kq,uq⟩⟩ := component hq oq NQ
  exact ⟨aux hp op ps fp (Or.inl kp) up (norm_units hp hq pq NQ fp).2,
    aux hq oq qs fq (Or.inr kq) (norm_units hq hp pq.symm NP fq).2 uq⟩

/-- The nonzero real part of P⁸ is strictly smaller than p⁴ in absolute value. -/
theorem q_lt_p_sq_of_real_dvd {p q : ℕ} {P : G}
    (hp : p.Prime) (op : p%2=1) (NP : normZ P=p)
    (D : (↑(q^2):ℤ) ∣ (P^8).re) : q<p^2 := by
  have odd : Odd (normZ P) := by rw [NP]; exact_mod_cast (Nat.odd_iff.mpr op)
  have gt : 1<normZ P := by rw [NP]; exact_mod_cast hp.one_lt
  obtain ⟨nzx,nzy⟩ := EFEComposite.pow_off_axes
    (by simpa using FullPrime.primitive_gaussian_power hp op NP 1)
    odd gt (by decide : 0<8)
  have N : (P^8).re^2+(P^8).im^2=(p:ℤ)^8 := by
    change normZ (P^8)=(p:ℤ)^8
    rw [normZ_pow,NP]
  have low := Int.le_of_dvd (abs_pos.mpr nzx) (show (↑(q^2):ℤ) ∣ |(P^8).re| by rwa [dvd_abs])
  have high : |(P^8).re| < (p:ℤ)^4 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,←pow_mul,show 4*2=8 by decide]
    nlinarith [sq_pos_of_ne_zero nzy]
  have H : (q:ℤ)^2 < ((p:ℤ)^2)^2 := by
    rw [←pow_mul]
    exact lt_of_le_of_lt (by exact_mod_cast low) high
  exact_mod_cast (sq_lt_sq₀ (by positivity : 0≤(q:ℤ)) (by positivity : 0≤(p:ℤ)^2)).mp H

#print axioms shared_offset_dvd
#print axioms shared_q_real_dvd
#print axioms shared_r_im_dvd
#print axioms q_lt_p_sq_of_real_dvd

/-- The projective fourth-power direction Z of R in the exact equations. -/
def strip (P Q Z : G) : Fin 4 → G :=
  ![(oddBlock P*oddBlock Q)^2*Z, (star P)^8*(star Q)^8*Z,
    (star P)^8*(star Q)^8*star Z, P^8*(star Q)^8*Z]

theorem projected_word (P Q R S : G) (j : Fin 4) :
    offset (raw P Q R S j)=(S^4*strip P Q (R^4) j).im := by
  apply congrArg Zsqrtd.im
  fin_cases j <;> simp [raw,strip,oddBlock,mul_pow,←pow_mul,star_pow] <;> ring

private theorem strip_linear (P Q Z : G) :
    strip P Q Z=fun j => (Z.re:G)*strip P Q 1 j+(Z.im:G)*strip P Q ⟨0,1⟩ j := by
  funext j
  fin_cases j <;> ext <;>
    simp [strip,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add] <;> ring

def A (P Q : G) : ℤ := area (errors (strip P Q 1)).1 (errors (strip P Q 1)).2

def B (P Q : G) : ℤ :=
  area (errors (strip P Q 1)).1 (errors (strip P Q ⟨0,1⟩)).2 +
    area (errors (strip P Q ⟨0,1⟩)).1 (errors (strip P Q 1)).2

def C (P Q : G) : ℤ := area (errors (strip P Q ⟨0,1⟩)).1 (errors (strip P Q ⟨0,1⟩)).2

theorem determinant_form (P Q Z : G) :
    determinant (strip P Q Z)=A P Q*Z.re^2+B P Q*Z.re*Z.im+C P Q*Z.im^2 := by
  rw [strip_linear]
  exact OneStarRankFour.determinant_quadratic _ _ Z.re Z.im

abbrev F := ZMod 83
local instance : Fact (Nat.Prime 83) := ⟨by decide⟩

def Congruent (X Y : G) : Prop := (X.re:F)=Y.re ∧ (X.im:F)=Y.im

private theorem cong_mul {X Y S T : G} (h : Congruent X Y) (k : Congruent S T) :
    Congruent (X*S) (Y*T) := by
  rcases h with ⟨xr,xi⟩
  rcases k with ⟨sr,si⟩
  constructor <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,xr,xi,sr,si]

private theorem cong_star {X Y : G} (h : Congruent X Y) :
    Congruent (star X) (star Y) :=
  ⟨h.1,by simpa only [Zsqrtd.im_star,Int.cast_neg] using congrArg Neg.neg h.2⟩

private theorem cong_pow {X Y : G} (h : Congruent X Y) (n : ℕ) :
    Congruent (X^n) (Y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨rfl,rfl⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact cong_mul ih h

private theorem cong_strip {P Q X Y : G} (Z : G) (hp : Congruent P X) (hq : Congruent Q Y) (j : Fin 4) :
    Congruent (strip P Q Z j) (strip X Y Z j) := by
  have K : Congruent Z Z := ⟨rfl,rfl⟩
  have op : Congruent (oddBlock P) (oddBlock X) := cong_mul (cong_pow hp 3) (cong_star hp)
  have oq : Congruent (oddBlock Q) (oddBlock Y) := cong_mul (cong_pow hq 3) (cong_star hq)
  have p8 := cong_pow (cong_star hp) 8
  have q8 := cong_pow (cong_star hq) 8
  fin_cases j
  · exact cong_mul (cong_pow (cong_mul op oq) 2) K
  · exact cong_mul (cong_mul p8 q8) K
  · exact cong_mul (cong_mul p8 q8) (cong_star K)
  · exact cong_mul (cong_mul (cong_pow hp 8) q8) K

private theorem cong_det {L H : Fin 4 → G} (h : ∀ i, Congruent (L i) (H i)) :
    (determinant L:F)=determinant H := by
  simp only [determinant,errors,area,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,
    Int.cast_sub,Int.cast_add,Int.cast_mul,(h 0).1,(h 0).2,(h 1).1,(h 1).2,
    (h 2).1,(h 2).2,(h 3).1,(h 3).2]

def fixedP : G := ⟨715,-422⟩
def fixedQ : G := ⟨4,1⟩
private def a83 : F := A fixedP fixedQ
private def b83 : F := B fixedP fixedQ
private def c83 : F := C fixedP fixedQ

private theorem nonzero_a : a83≠0 := by decide +kernel

/-- Kernel enumeration of all 83 values of a possible square root. -/
theorem nonsquare_delta : ∀ t : F, t^2≠b83^2-4*a83*c83 := by
  decide +kernel

private theorem no_projective_root (x y : F) (nz : x≠0 ∨ y≠0)
    (h : a83*x^2+b83*x*y+c83*y^2=0) : False := by
  by_cases hy : y=0
  · have hx : x≠0 := nz.resolve_right (fun k => k hy)
    exact mul_ne_zero nonzero_a (pow_ne_zero 2 hx) (by simpa [hy] using h)
  · have D : (2*a83*x+b83*y)^2=(b83^2-4*a83*c83)*y^2 := by
      linear_combination 4*a83*h
    apply nonsquare_delta ((2*a83*x+b83*y)/y)
    rw [div_pow]
    exact (div_eq_iff (pow_ne_zero 2 hy)).2 D

/-- The entire pair of residue classes modulo 83 is excluded, for all free
blocks R and S with unit R norm modulo 83 and S nonzero. -/
theorem excluded_mod83 {P Q R S : G} {a b : ℤ}
    (hp : Congruent P fixedP) (hq : Congruent Q fixedQ)
    (hr : (normZ R:F)≠0) (hs : S≠0)
    (aligned : ∀ j, offset (raw P Q R S j)=directions a b j) : False := by
  let Z := R^4
  let x : F := Z.re
  let y : F := Z.im
  have nz : x≠0 ∨ y≠0 := by
    by_contra! h
    have H : (normZ Z:F)=0 := by
      simp only [normZ,Int.cast_add,Int.cast_pow]
      change x^2+y^2=0
      simp [h.1,h.2]
    rw [show Z=R^4 by rfl,normZ_pow,Int.cast_pow] at H
    exact (pow_ne_zero 4 hr) H
  have z : determinant (strip P Q Z)=0 :=
    determinant_needed (W:=S^4) (pow_ne_zero 4 hs)
      (fun j => (projected_word P Q R S j).symm.trans (aligned j))
  have D := cong_det (cong_strip Z hp hq)
  rw [z,Int.cast_zero,determinant_form fixedP fixedQ] at D
  apply no_projective_root x y nz
  simpa only [a83,b83,c83,x,y,Int.cast_add,Int.cast_mul,Int.cast_pow] using D.symm

#print axioms determinant_form
#print axioms excluded_mod83

/-- In the inspected orbit, deleting the shared corner retains the common
Gaussian factor (star Q)⁴ S² in the other three words. -/
theorem retained_common_size {P Q R S : G} {a b E : ℤ}
    (prim : EFEComposite.Primitive ((star Q)^4*S^2))
    (oddG : Odd (normZ ((star Q)^4*S^2)))
    (pos : 0<E) (oddE : Odd E) (norms : ∀ j, normZ (raw P Q R S j)=E)
    (nz : ∀ j, directions a b j≠0)
    (h : ∀ j, offset (raw P Q R S j)=directions a b j) :
    (normZ ((star Q)^4*S^2))^2 < 2*E := by
  let g := (star Q)^4*S^2
  have lay : Layout (offset (raw P Q R S 0)) (offset (raw P Q R S 1))
      (offset (raw P Q R S 2)) (offset (raw P Q R S 3)) := by
    refine ⟨a,b,Or.inl ?_,Or.inl ?_,Or.inl ?_,Or.inl ?_⟩
    all_goals simp [h,directions]
  have divs (i : Fin 3) : g ∣ raw P Q R S (retained 0 i) ∨
      g ∣ star (raw P Q R S (retained 0 i)) := by
    left
    fin_cases i
    · exact ⟨(star P)^4*R^2,by change (star P)^4*(star Q)^4*R^2*S^2=_; dsimp [g]; ring⟩
    · exact ⟨(star P)^4*(star R)^2,by change (star P)^4*(star Q)^4*(star R)^2*S^2=_; dsimp [g]; ring⟩
    · exact ⟨P^4*R^2,by change P^4*(star Q)^4*R^2*S^2=_; dsimp [g]; ring⟩
  have cert := layout_common_factor (g:=g) prim oddG pos oddE norms
    (fun j => (h j).symm ▸ nz j) lay 0 divs
  simpa [g] using cert

#print axioms retained_common_size

/-- The projective real-part equation at q=17, as a homogeneous polynomial. -/
theorem real_eighth (x y : ℤ) :
    ((⟨x,y⟩ : G)^8).re=x^8-28*x^6*y^2+70*x^4*y^4-28*x^2*y^6+y^8 := by
  simp only [pow_succ,pow_zero,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_one,Zsqrtd.im_one]
  ring

abbrev F289 := ZMod 289

def slopePolynomial (t : F289) := 1-28*t^2+70*t^4-28*t^6+t^8

def slopes17 : List F289 := [15,37,77,125,164,212,252,274]

/-- Every residue in the q=17 affine chart is accounted for. -/
theorem slopes17_complete : ∀ t : F289, slopePolynomial t=0 ↔ t∈slopes17 := by
  decide +kernel

/-- Completeness of the slope table on the unit real-coordinate chart. -/
theorem slopes17_normalize (x y : ℤ) (ux : IsUnit (x:F289)) :
    (289:ℤ) ∣ ((⟨x,y⟩ : G)^8).re ↔ ∃ t∈slopes17, (y:F289)=(x:F289)*t := by
  have E (t : F289) (h : (y:F289)=(x:F289)*t) :
      (((⟨x,y⟩ : G)^8).re:F289)=(x:F289)^8*slopePolynomial t := by
    simp only [real_eighth,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,h,slopePolynomial]
    ring
  change ((289:ℕ):ℤ) ∣ _ ↔ _
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    have uu := ux.pow 8
    obtain ⟨u,hu⟩ := ux
    let t : F289 := (y:F289)*(↑u⁻¹:F289)
    have ht : (y:F289)=(x:F289)*t := by
      rw [←hu]
      calc
        (y:F289) = (y:F289)*((u:F289)*(↑u⁻¹:F289)) := by simp
        _ = (u:F289)*t := by dsimp [t]; ring
    have z := (E t ht).symm.trans h
    exact ⟨t,(slopes17_complete t).mp (uu.mul_right_inj.mp (by simpa using z)),ht⟩
  · rintro ⟨t,ht,eq⟩
    rw [E t eq,(slopes17_complete t).mpr ht,mul_zero]

#print axioms slopes17_normalize

end MagicSquareCenter.Witness.FourPrimeSharedColumn
