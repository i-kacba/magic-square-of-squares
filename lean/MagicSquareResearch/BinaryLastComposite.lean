import MagicSquareResearch.ThreePrimeBinaryLast
import MagicSquareResearch.BinaryLastCompositeLift

/-! Class 17 with arbitrary coprime odd block norms. -/
namespace ThreePrimeResidual.Physical.Binary.Last.Composite
open MagicSquareCenter

private theorem normCast (z : G) : (normZ z:G)=z*star z := by
  rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]

private theorem norm_nonneg (z : G) : 0 ≤ normZ z := by unfold normZ; positivity

private theorem star_dvd {a b : G} (h : a ∣ b) : star a ∣ star b := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨star c,by rw [star_mul,mul_comm]⟩

private theorem factor_bound (a c : G) {s : ℤ} (hc : normZ c = s ^ 2) (sp : 0 ≤ s) :
    normZ (a^2+c)≤(normZ a+s)^2 := by
  let z := a^2
  have zn : z.re^2+z.im^2=(normZ a)^2 := normZ_pow a 2
  have cn : c.re^2+c.im^2=s^2 := hc
  have eq : (z.re*c.re+z.im*c.im)^2+(z.re*c.im-z.im*c.re)^2=(normZ a*s)^2 := by
    rw [mul_pow,←zn,←cn]; ring
  have dot : z.re*c.re+z.im*c.im ≤ normZ a*s := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg a) sp)
    nlinarith only [eq,sq_nonneg (z.re*c.im-z.im*c.re)]
  change (z+c).re^2+(z+c).im^2≤(normZ a+s)^2
  simp only [Zsqrtd.re_add,Zsqrtd.im_add]
  nlinarith only [zn,cn,dot]

private theorem bound_divisor {a q c w : G} (neq : normZ a ≠ normZ q)
    (cn : normZ c = (normZ q)^2) (h : w^4 ∣ a^2+c) :
    (normZ w)^4 ≤ (normZ a+normZ q)^2 := by
  have nz : a^2+c ≠ 0 := by
    intro e
    have H := congrArg normZ (eq_neg_iff_add_eq_zero.mpr e)
    rw [normZ_pow,normZ_eq (-c),Zsqrtd.norm_neg,←normZ_eq,cn] at H
    exact neq (le_antisymm (le_of_sq_le_sq H.le (norm_nonneg q))
      (le_of_sq_le_sq H.ge (norm_nonneg a)))
  have np : 0 < normZ (a^2+c) := by
    rw [normZ_eq]
    exact lt_of_le_of_ne (GaussianInt.norm_nonneg _) (Ne.symm (GaussianInt.norm_eq_zero.not.mpr nz))
  have D : (normZ w)^4 ∣ normZ (a^2+c) := by
    obtain ⟨v,V⟩ := h
    exact ⟨normZ v,by rw [V,normZ_mul,normZ_pow]⟩
  exact (Int.le_of_dvd np D).trans (factor_bound a c cn (norm_nonneg q))

private def I : G := ⟨0,1⟩

/-- The factor containing the assigned Gaussian fourth power for each sign. -/
def term (q : G) (b : ℤ) : G := if b=1 then I*star (q^2) else star (q^2)

private theorem term_norm (q : G) (b : ℤ) : normZ (term q b)=(normZ q)^2 := by
  have i : normZ I=1 := by norm_num [I,normZ]
  by_cases H : b=1 <;> simp [term,H,normZ_mul,normZ_star,normZ_pow,i]

private theorem factor {a q : G} {b : ℤ} (sb : b=1 ∨ b= -1) :
    (a^2+term q b)*(a^2-term q b)=a^4+(b:G)*star (q^4) := by
  have I2 : I^2 = (-1:G) := by decide
  have t2 : (term q b)^2= -(b:G)*star (q^4) := by
    rcases sb with rfl|rfl
    · change (I*star (q^2))^2= -((1:ℤ):G)*star (q^4)
      rw [mul_pow,I2]
      simp only [star_pow,←pow_mul,Nat.reduceMul,Int.cast_one]
    · change (star (q^2))^2= -((-1:ℤ):G)*star (q^4)
      simp only [star_pow,←pow_mul,Nat.reduceMul,Int.cast_neg,Int.cast_one,neg_neg,one_mul]
  linear_combination -t2

/-- The entire power at each split prime goes into one sign factor.
Primitivity rules out assigning opposite components above one rational prime
to different sides. -/
theorem partition {a q z : G} (zp : EFEComposite.Primitive z) (zo : Odd (normZ z))
    (cop : (normZ z).natAbs.Coprime (normZ a).natAbs) (neq : normZ a≠normZ q)
    {b : ℤ} (sb : b=1 ∨ b= -1) (div : (star z)^4 ∣ a^4+(b:G)*star (q^4)) :
    ∃ v w : G, star z=v*w ∧
      v^4 ∣ a^2+term q b ∧ w^4 ∣ a^2-term q b ∧
      IsCoprime (normZ v) (normZ w) ∧
      (normZ v)^4 ≤ (normZ a+normZ q)^2 ∧ (normZ w)^4 ≤ (normZ a+normZ q)^2 := by
  let t := term q b
  have fac : (a^2+t)*(a^2-t)=a^4+(b:G)*star (q^4) := factor sb
  have div4 : (star z)^4 ∣ (a^2+t)*(a^2-t) := fac ▸ div
  obtain ⟨v,w,vd,wd,part⟩ := exists_dvd_and_dvd_of_dvd_mul ((dvd_pow_self _ (by decide : 4≠0)).trans div4)
  have vs : v ∣ star z := part ▸ dvd_mul_right .. 
  have ws : w ∣ star z := part ▸ dvd_mul_left .. 
  have wa : IsCoprime (star z) a := cop_gauss (by rwa [normZ_star])
  have w2 : IsCoprime (star z) (2:G) := by
    have h := (Int.isCoprime_two_right.mpr (show Odd (normZ (star z)) by simpa [normZ_star] using zo)).map
      (Int.castRingHom G)
    change IsCoprime (normZ (star z):G) (2:G) at h
    rw [normCast] at h
    exact h.of_mul_left_left
  have sep := w2.mul_right (wa.pow_right (n:=2))
  have isolate {x f g : G} (xs : x ∣ star z) (xf : x ∣ f) (sum : f+g=2*a^2) :
      IsCoprime x g := by
    rw [←isRelPrime_iff_isCoprime]
    intro d dx dg
    exact (sep.of_isCoprime_of_dvd_left (dx.trans xs)).isUnit_of_dvd
      (sum ▸ dvd_add (dx.trans xf) dg)
  have vm : IsCoprime v (a^2-t) := isolate vs vd (by ring)
  have wp : IsCoprime w (a^2+t) := isolate ws wd (by ring)
  have dv4 : v^4 ∣ a^2+t := (vm.pow_left (m:=4)).dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd vs 4).trans div4)
  have dw4 : w^4 ∣ a^2-t := (wp.pow_left (m:=4)).dvd_of_dvd_mul_left
    ((pow_dvd_pow_of_dvd ws 4).trans div4)
  have cw := (cop_conj zp zo).symm
  have vv : IsCoprime v w := vm.of_isCoprime_of_dvd_right wd
  have vc : IsCoprime v (star w) := (cw.of_isCoprime_of_dvd_left vs).of_isCoprime_of_dvd_right (by simpa using star_dvd ws)
  have cv : IsCoprime (star v) w := ((cw.of_isCoprime_of_dvd_left ws).of_isCoprime_of_dvd_right (by simpa using star_dvd vs)).symm
  have cc : IsCoprime (star v) (star w) := by
    obtain ⟨k,l,H⟩ := vv
    exact ⟨star k,star l,by simpa [star_add,star_mul,mul_comm] using congrArg star H⟩
  have cn := (vv.mul_right vc).mul_left (cv.mul_right cc)
  rw [←normCast,←normCast] at cn
  obtain ⟨i,j,B⟩ := cn
  have cn' : IsCoprime (normZ v) (normZ w) := ⟨i.re,j.re,by
    simpa [Zsqrtd.re_add,Zsqrtd.re_mul] using congrArg Zsqrtd.re B⟩
  refine ⟨v,w,part,dv4,dw4,cn',bound_divisor neq (term_norm q b) dv4,?_⟩
  apply bound_divisor neq (c:= -t)
  · simpa [normZ_eq] using term_norm q b
  · simpa only [sub_eq_add_neg] using dw4

/-- Reducing the two normalized alignments on the same Gaussian component
gives a quartic congruence at the square of the entire third norm. -/
theorem norm_congruence {P Q u : G} (prim : EFEComposite.Primitive u)
    (cop : IsCoprime u (star u)) {b : ℤ}
    (E : Q*u+(b:G)*star Q*u+(-b:G)*Q*star u=star u*star P)
    (F : 2*P*u+(-b:G)*P*star u+(b:G)*star P*u=2*star u*star Q) :
    normZ u ∣ normZ P-2*normZ Q := by
  have e : (star P+(b:G)*Q)*star u=(Q+(b:G)*star Q)*u := by
    linear_combination -E
  have f : (2*star Q+(b:G)*P)*star u=(2*P+(b:G)*star P)*u := by
    linear_combination -F
  have d₁ : u ∣ star P+(b:G)*Q := cop.dvd_of_dvd_mul_right (e ▸ dvd_mul_left ..)
  have d₂ : u ∣ 2*star Q+(b:G)*P := cop.dvd_of_dvd_mul_right (f ▸ dvd_mul_left ..)
  apply primitive_norm_dvd_integer prim
  have eq : ((normZ P-2*normZ Q:ℤ):G)=P*(star P+(b:G)*Q)-Q*(2*star Q+(b:G)*P) := by
    push_cast
    rw [normCast,normCast]
    ring
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_right d₁ _) (dvd_mul_of_dvd_right d₂ _)

private theorem factor_divisor {P Q u : G} (un : u≠0) (prim : EFEComposite.Primitive u)
    (cop : IsCoprime u (star u)) {b : ℤ} (sb : b=1 ∨ b= -1)
    (E : Q*u+(b:G)*star Q*u+(-b:G)*Q*star u=star u*star P) :
    (star u)^2∣P+(b:G)*star Q := by
  have e := congrArg star E
  simp only [star_add,star_mul,star_intCast,star_neg,star_star] at e
  have E' : u*(P+(b:G)*star Q)=(star Q+(b:G)*Q)*star u := by
    linear_combination -e
  have A : u∣star Q+(b:G)*Q := cop.dvd_of_dvd_mul_right (E' ▸ dvd_mul_right ..)
  have D : (normZ u:G)∣star Q+(b:G)*Q := by
    rcases sb with rfl|rfl
    · have h : star Q+((1:ℤ):G)*Q=((2*Q.re:ℤ):G) := by
        ext <;> simp [Zsqrtd.re_add,Zsqrtd.im_add]; ring
      rw [h] at A ⊢
      exact map_dvd (Int.castRingHom G) (primitive_norm_dvd_integer prim A)
    · let I : G := ⟨0,1⟩
      have h : star Q+((-1:ℤ):G)*Q=(-I)*((2*Q.im:ℤ):G) := by
        ext <;> simp [I,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
      have hh : (star Q+((-1:ℤ):G)*Q)*I=((2*Q.im:ℤ):G) := by
        rw [h]
        ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul]
      have A' : u∣((2*Q.im:ℤ):G) := hh ▸ dvd_mul_of_dvd_left A I
      have D' := map_dvd (Int.castRingHom G) (primitive_norm_dvd_integer prim A')
      rw [h]
      exact dvd_mul_of_dvd_right D' _
  obtain ⟨w,W⟩ := D
  refine ⟨w,mul_left_cancel₀ un ?_⟩
  rw [E',W,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  ring

/-- Necessary conditions on an actual fit. Each fourth power belongs to
its indicated sign factor; both norm parts must be nontrivial. -/
structure Obstruction (A : Fin 3 → G) where
  sign : ℤ
  sign_cases : sign = 1 ∨ sign = -1
  plus : G
  minus : G
  factorization : star (A 2) = plus * minus
  plus_dvd : plus^4 ∣ (A 0)^2 + term (A 1) sign
  minus_dvd : minus^4 ∣ (A 0)^2 - term (A 1) sign
  coprime : IsCoprime (normZ plus) (normZ minus)
  plus_nontrivial : 1 < normZ plus
  minus_nontrivial : 1 < normZ minus
  plus_bound : (normZ plus)^4 ≤ (normZ (A 0)+normZ (A 1))^2
  minus_bound : (normZ minus)^4 ≤ (normZ (A 0)+normZ (A 1))^2
  plus_relative : normZ plus < 20*(normZ minus)^3
  minus_relative : normZ minus < 20*(normZ plus)^3
  norm_difference : (normZ (A 2))^2 ∣ (normZ (A 0))^4-2*(normZ (A 1))^4
  cubic_scale : ∃ j : ℤ, j∣5 ∧ (j:G)*(A 1)^4=cubic sign ((A 2)^2)

private theorem normalized {A : Fin 3 → G} (B : Blocks A) {b c d μ h : ℤ}
    (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1) (bound : |μ*h|<6)
    (E : let P := (A 0)^4; let Q := (A 1)^4; let u := (A 2)^2
         Q*u+(b:G)*star Q*u+(c:G)*Q*star u=(μ:G)*star u*star P)
    (F : let P := (A 0)^4; let Q := (A 1)^4; let u := (A 2)^2
         2*P*u+(c:G)*P*star u+(d:G)*star P*u=(2*h:G)*star u*star Q) : Nonempty (Obstruction A) := by
  let z := A 2
  let u := z^2
  let P := (A 0)^4
  let Q := (A 1)^4
  have q0 := EFEComposite.nonzero_of_norm_gt (B.big 1)
  have z0 := EFEComposite.nonzero_of_norm_gt (B.big 2)
  have un : u≠0 := pow_ne_zero 2 z0
  have prim := EFEComposite.primitive_pow (B.primitive 2) (B.odd 2) 2
  have Qp := EFEComposite.primitive_pow (B.primitive 1) (B.odd 1) 4
  have ax := EFEComposite.pow_off_axes (B.primitive 2) (B.odd 2) (B.big 2) (show 0<2 by decide)
  have uo : Odd (normZ u) := by rw [normZ_pow]; exact (B.odd 2).pow
  have co := cop_conj prim uo
  have big : 12<normZ u := by
    have no : normZ z≠3 := by
      intro N
      have H := congrArg (fun x : ℤ => (x:ZMod 4)) N
      have table : ∀ s t : ZMod 4, s^2+t^2≠3 := by decide
      exact table _ _ (by simpa [normZ] using H)
    have gt := B.big 2
    obtain ⟨v,V⟩ := B.odd 2
    have lb : 4≤normZ z := by change 1<normZ z at gt; change normZ z=2*v+1 at V; omega
    rw [normZ_pow]
    nlinarith [mul_nonneg (show 0≤normZ z-4 by omega) (show 0≤normZ z+4 by omega)]
  have p8 := (fourth_eight (A 0) (B.odd 0)).1
  have q8 := (fourth_eight (A 1) (B.odd 1)).1
  have u8 : AtEight (u^2) 1 := by rw [show u^2=z^4 by dsimp [u]; ring]; exact (fourth_eight z (B.odd 2)).1
  have s8 : AtEight (u*star u) 1 := by
    rw [←Zsqrtd.norm_eq_mul_conj,←normZ_eq,normZ_pow,Int.cast_pow]
    exact (fourth_eight z (B.odd 2)).2
  obtain ⟨m1,h1,db,cb⟩ := phase_cases un co prim big (pow_ne_zero 4 q0) p8 q8 u8 s8 sb sc sd bound E F
  subst μ; subst h; subst d; subst c
  dsimp only at E F
  simp only [Int.cast_one,one_mul,mul_one] at E F
  have e : Q*u+(b:G)*star Q*u+(-b:G)*Q*star u=star u*star P := E
  have f : 2*P*u+(-b:G)*P*star u+(b:G)*star P*u=2*star u*star Q := F
  obtain ⟨k,_,ph,qh,key⟩ := height Qp ax.1 ax.2 sb e f
  have div : (star z)^4∣P+(b:G)*star Q := by
    simpa only [u,star_pow,←pow_mul,Nat.reduceMul] using factor_divisor un prim co sb e
  have neq : normZ (A 0)≠normZ (A 1) := by
    intro eq
    have C := B.cop 0 1 (by decide)
    rw [eq,Nat.coprime_self] at C
    have g := B.big 1
    have S := Int.natCast_natAbs (normZ (A 1))
    rw [abs_of_nonneg (show 0≤normZ (A 1) by omega)] at S
    omega
  obtain ⟨v,w,parts,dv,dw,cp,vb,wb⟩ :=
    partition (B.primitive 2) (B.odd 2) (B.cop 2 0 (by decide)) neq sb div
  let L := normZ (A 0)
  let R := normZ (A 1)
  let s := normZ z
  let M := max L R
  have lp : 0<L := by have H := B.big 0; omega
  have rp : 0<R := by have H := B.big 1; omega
  have sp : 0<s := by have H := B.big 2; change 1<s at H; omega
  change normZ ((A 0)^4)<25*normZ (z^2)^3 at ph
  change normZ ((A 1)^4)<25*normZ (z^2)^3 at qh
  rw [normZ_pow,normZ_pow] at ph qh
  have boundM : M^4<25*s^6 := by
    dsimp only [M]
    rcases le_total L R with h|h
    · rw [max_eq_right h]; nlinarith only [qh]
    · rw [max_eq_left h]; nlinarith only [ph]
  have mp : 0<M := lt_of_lt_of_le lp (le_max_left ..)
  have boundM' : M^2<5*s^3 := by
    apply (sq_lt_sq₀ (sq_nonneg M) (mul_nonneg (by decide) (pow_nonneg sp.le _))).mp
    nlinarith only [boundM]
  have sum : (L+R)^2≤(2*M)^2 := by
    have a : L≤M := le_max_left .. 
    have b : R≤M := le_max_right ..
    exact (sq_le_sq₀ (add_nonneg lp.le rp.le) (mul_nonneg (by decide) mp.le)).mpr (by linarith)
  have prod : s=normZ v*normZ w := by
    have H := congrArg normZ parts
    simpa [s,z,normZ_star,normZ_mul] using H
  have combined : (L+R)^2<20*s^3 := by nlinarith only [sum,boundM']
  have vp : 0<normZ v := by
    by_contra! h
    have Z : normZ v=0 := le_antisymm h (norm_nonneg v)
    rw [Z,zero_mul] at prod
    omega
  have wp : 0<normZ w := by
    by_contra! h
    have Z : normZ w=0 := le_antisymm h (norm_nonneg w)
    rw [Z,mul_zero] at prod
    omega
  have endpoint' : ¬s<20 := fun small => endpoint (B.odd 2) small ax.2 b k key
  have relative {r t : ℤ} (rp : 0<r) (pr : s=r*t) (rb : r^4 ≤ (L+R)^2) :
      r<20*t^3 := by
    have H := rb.trans_lt combined
    rw [pr,mul_pow,pow_succ r 3] at H
    exact lt_of_mul_lt_mul_left (by nlinarith only [H] : r^3*r<r^3*(20*t^3)) (pow_nonneg rp.le _)
  have vr := relative vp prod vb
  have wr := relative wp (prod.trans (mul_comm ..)) wb
  have vn : 1<normZ v := by
    by_contra! h
    have L : normZ v=1 := by omega
    rw [L,one_mul] at prod
    exact endpoint' (by simpa [L,←prod] using wr)
  have wn : 1<normZ w := by
    by_contra! h
    have L : normZ w=1 := by omega
    rw [L,mul_one] at prod
    exact endpoint' (by simpa [L,←prod] using vr)
  have cong := norm_congruence prim co e f
  change normZ (z^2) ∣ normZ ((A 0)^4)-2*normZ ((A 1)^4) at cong
  simp only [normZ_pow] at cong
  exact ⟨⟨b,sb,v,w,parts,dv,dw,cp,vn,wn,vb,wb,vr,wr,cong,exact_lift Qp prim uo sb e f⟩⟩

/-- Class 17 forces a split into two coprime nonunit fourth-power placements
and a quartic congruence, in either norm order of the full blocks. -/
theorem obstruction {A : Fin 3 → G} (B : Blocks A) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord 17 A) x y) :
    Nonempty (Obstruction A) := by
  obtain ⟨x',y',μ,h,U,V,_,_,_,_,bound⟩ := two_quotients (n:=17) (by decide) (by decide) B distinct fit
  obtain ⟨a,b,c,d,sa,sb,sc,sd,E,F⟩ := alignment B U V (MagicNumbers.magnitudes_of_fits distinct fit).1
  rcases sa with rfl|rfl
  · apply normalized B sb sc sd (μ:=μ) (h:=h) (by simpa using bound)
    · push_cast at E ⊢; linear_combination E
    · push_cast at F ⊢; linear_combination F
  · apply normalized B (b:= -b) (c:= -c) (d:= -d) (μ:= -μ) (h:= -h)
      (by omega) (by omega) (by omega) (by simpa using bound)
    · push_cast at E ⊢; linear_combination -E
    · push_cast at F ⊢; linear_combination -F

#print axioms partition
#print axioms norm_congruence
#print axioms obstruction
end ThreePrimeResidual.Physical.Binary.Last.Composite
