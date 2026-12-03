import MagicSquareResearch.ThreePrimeCubedContentCoupledPair
import MagicSquareResearch.EFERungeCompositeComponent
import MagicSquareResearch.ThreePrimeSharedCornerBalancedCore

/-! The depth-two cubed row gives a comparison modulo p⁴.
The two simple-prime squares then close the three remaining two-star cones. -/
namespace ThreePrimeResidual.CubedContent.Coupled
open MagicSquareCenter StageTwo Physical FullPrime ContentCensus
open Physical.Binary.ThreeBlock

private theorem unit_four {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬(p:ℤ) ∣ a) :
    IsUnit (a : ZMod ((p^2)^2)) := by
  have hn : ¬p ∣ a.natAbs := fun h => ha (Int.natCast_dvd.mpr h)
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d:=4) (by decide) (a:=a.natAbs)).2 hn
  rw [←pow_mul,show (2*2:ℕ)=4 by decide]
  cases a with
  | ofNat a => simpa using hu
  | negSucc a => simpa [add_comm] using hu.neg

private theorem cancel_four {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬(p:ℤ) ∣ a)
    (h : (↑((p^2)^2):ℤ) ∣ a*b) : (↑((p^2)^2):ℤ) ∣ b := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  rw [Int.cast_mul] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((unit_four hp ha).mul_right_inj.mp (by simpa using e))

private theorem two_free {p : ℕ} (hp : p.Prime) (po : p % 2 = 1) : ¬(p:ℤ)∣2 := by
  intro h
  have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
  have := hp.two_le
  omega

private theorem coords_four {p : ℕ} (hp : p.Prime) (po : p % 2=1)
    (f : G →+* ZMod ((p^2)^2)) {w : G} (rel : PM (f w) (f (star w))) :
    (↑((p^2)^2):ℤ) ∣ w.re ∨ (↑((p^2)^2):ℤ) ∣ w.im := by
  have two : IsUnit (2 : ZMod ((p^2)^2)) := by simpa using unit_four hp (two_free hp po)
  let I : G := ⟨0,1⟩
  have II : I * (-I) = 1 := by decide
  have fi : IsUnit (f I) :=
    IsUnit.of_mul_eq_one (f (-I)) (by simpa only [map_mul,map_one] using congrArg f II)
  rcases rel with h|h
  · right
    have eqn : w-star w= (2:G)*I*(w.im:ℤ) := by
      ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    have zero := congrArg f eqn
    simp only [map_sub,map_mul,map_ofNat,map_intCast,h,sub_self] at zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      ((two.mul fi).mul_right_inj.mp (by simpa using zero.symm))
  · left
    have eqn : w+star w=(2:G)*(w.re:ℤ) := by
      ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    have zero := congrArg f eqn
    simp only [map_add,map_mul,map_ofNat,map_intCast,h,neg_add_cancel] at zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (two.mul_right_inj.mp (by simpa using zero.symm))

private theorem fourth_height {p : ℕ} (hp : p.Prime) (po : p % 2=1) {w : G}
    (free : ¬(p:ℤ)∣normZ w) (axes : (w^2).re≠0 ∧ (w^2).im≠0)
    (div : (↑((p^2)^2):ℤ) ∣ (w^2).re ∨ (↑((p^2)^2):ℤ) ∣ (w^2).im) :
    (p:ℤ)^8 < 2*normZ w := by
  let a := w.re
  let b := w.im
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have two := two_free hp po
  have ab : ¬((p:ℤ)∣a ∧ (p:ℤ)∣b) := by
    rintro ⟨d,e⟩
    exact free (dvd_add (d.trans (dvd_pow_self _ (by decide : 2≠0)))
      (e.trans (dvd_pow_self _ (by decide : 2≠0))))
  have pm : ¬((p:ℤ)∣a-b ∧ (p:ℤ)∣a+b) := by
    rintro ⟨d,e⟩
    have da : (p:ℤ)∣2*a := by rw [show 2*a=(a+b)+(a-b) by ring]; exact dvd_add e d
    have db : (p:ℤ)∣2*b := by rw [show 2*b=(a+b)-(a-b) by ring]; exact dvd_sub e d
    exact ab ⟨(pr.dvd_mul.mp da).resolve_left two,(pr.dvd_mul.mp db).resolve_left two⟩
  have split {x y : ℤ} (h : ¬((p:ℤ)∣x ∧ (p:ℤ)∣y))
      (dv : (↑((p^2)^2):ℤ)∣x*y) : (↑((p^2)^2):ℤ)∣x ∨ (↑((p^2)^2):ℤ)∣y := by
    by_cases hx : (p:ℤ)∣x
    · exact Or.inl (cancel_four hp (fun hy => h ⟨hx,hy⟩) (mul_comm x y ▸ dv))
    · exact Or.inr (cancel_four hp hx dv)
  have limit {u : ℤ} (h : (↑((p^2)^2):ℤ)∣u) (ne : u≠0) : (p:ℤ)^8≤u^2 := by
    have d := Int.le_of_dvd (abs_pos.mpr ne) (show (↑((p^2)^2):ℤ) ∣ |u| by rwa [dvd_abs])
    simp only [Nat.cast_pow,←pow_mul] at d
    nlinarith only [pow_le_pow_left₀ (show (0:ℤ)≤(p:ℤ)^4 by positivity) d 2,sq_abs u]
  have E : (w^2).re=(a-b)*(a+b) := by simp [pow_two,Zsqrtd.re_mul,a,b]; ring
  have F : (w^2).im=2*(a*b) := by simp [pow_two,Zsqrtd.im_mul,a,b]; ring
  have bound : (p:ℤ)^8 ≤ 2*(a^2+b^2) := by
    rcases div with h|h
    · rw [E] at h
      have n : (a-b)*(a+b) ≠ 0 := E ▸ axes.1
      rcases split pm h with hm|hp
      · nlinarith only [limit hm (left_ne_zero_of_mul n),sq_nonneg (a+b)]
      · nlinarith only [limit hp (right_ne_zero_of_mul n),sq_nonneg (a-b)]
    · rw [F] at h
      have n : a*b≠0 := by intro hh; exact axes.2 (by rw [F,hh,mul_zero])
      rcases split ab (cancel_four hp two h) with ha|hb
      · nlinarith only [limit ha (left_ne_zero_of_mul n),sq_nonneg a,sq_nonneg b]
      · nlinarith only [limit hb (right_ne_zero_of_mul n),sq_nonneg a,sq_nonneg b]
  obtain ⟨i,hi⟩ := (odd_prime po).pow (n:=8)
  change (p:ℤ)^8 < 2*(a^2+b^2)
  omega

private theorem deep_marker (D : PrimeWords) {I : Indices} (e : I 2 0=2) :
    (↑((D.p^2)^2):ℤ) ∣ offset (words D I 2) := by
  have h : D.a*star D.a=(D.p:G) := by
    rw [←Int.cast_natCast,←D.na,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have E : block D.a 6 2=((D.p^2:ℕ):G)*(star D.a)^2 := by
    norm_num [block,Nat.cast_pow,←h,mul_pow]
    ring
  have d : ((D.p^2:ℕ):G) ∣ words D I 2 := by
    change ((D.p^2:ℕ):G) ∣ block D.a 6 (I 2 0)*block D.b 2 (I 2 1)*block D.c 2 (I 2 2)
    rw [e,E]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  simpa only [Nat.cast_pow,←pow_mul] using rational_square_divides_offset d

private theorem deep_pair (D : PrimeWords) {I : Indices} {σ : Fin 4 → Bool}
    (L : Both (signedOffsets (words D I) σ)) (e : I 2 0=2)
    (C : G) (cop : D.p.Coprime (normZ C).natAbs)
    (u v : ℕ) (nz : 0 < u+v)
    (U : words D I 0 = (star D.a)^6*C*((star D.b)^u*(star D.c)^v))
    (V : words D I 1 = (star D.a)^6*C*star ((star D.b)^u*(star D.c)^v)) :
    (D.p:ℤ)^8 < 2*((D.q:ℤ)^u*(D.r:ℤ)^v) := by
  let B := (star D.a)^6*C
  let W := (star D.b)^u*(star D.c)^v
  have ap := primitive_gaussian_power D.hp D.po D.na 2
  have an : normZ (D.a^2)=(D.p:ℤ)^2 := by rw [normZ_pow,D.na]
  have oddA : Odd (normZ (D.a^2)) := by rw [an]; exact (odd_prime D.po).pow
  obtain ⟨P⟩ := EFERunge.component_at_divisor ap oddA (s:=D.p^2)
    (by simpa only [an,Nat.cast_pow] using (dvd_refl ((D.p:ℤ)^2)))
  let f : G →+* ZMod ((D.p^2)^2) := P.f
  have fa : IsUnit (f (star D.a)^2) := by simpa only [f,star_pow,map_pow] using P.other
  have fa' : IsUnit (f (star D.a)) := by
    exact isUnit_of_mul_isUnit_left
      (show IsUnit (f (star D.a) * f (star D.a)) by simpa only [pow_two] using fa)
  have FB : IsUnit (f B) := by
    simp only [B,map_mul,map_pow]
    exact (fa'.pow 6).mul (EFERunge.units_at_coprime_norm f (s:=D.p^2) (cop.pow_left 2)).1
  have p4 : f D.a^4=0 := by
    simpa only [f,map_pow,←pow_mul] using P.kill
  have ZB : f (star B)^2=0 := by
    simp only [B,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul]
    rw [show (6*2:ℕ)=4*3 by decide,pow_mul,p4,zero_pow (by decide : (3:ℕ)≠0),mul_zero]
  have E : PM (offset (words D I 0):ZMod ((D.p^2)^2))
      (offset (words D I 1):ZMod ((D.p^2)^2)) := by
    simpa [show weight (2:Fin 4) 0=1 by decide, show weight (2:Fin 4) 1=1 by decide,
      conjugate] using
      pair_projection (m:=2) (i:=0) (j:=1) L (deep_marker D e) false false
  change words D I 0=B*W at U
  change words D I 1=B*star W at V
  rw [U,V] at E
  have cmp : PM (f (W^2)) (f (star (W^2))) := by
    rcases E with h|h
    · left
      simpa only [Int.cast_one,one_mul,star_pow,map_pow] using
        SharedCornerBalanced.projection_reduce f FB ZB (Z:=W) (W:=star W) (c:=1) (d:=1) (by simpa using h)
    · right
      simpa only [Int.cast_one,Int.cast_neg,one_mul,neg_one_mul,star_pow,map_pow] using
        SharedCornerBalanced.projection_reduce f FB ZB (Z:=W) (W:=star W) (c:=1) (d:= -1) (by simpa using h)
  have nW : normZ W=(D.q:ℤ)^u*(D.r:ℤ)^v := by simp [W,normZ_mul,normZ_pow,normZ_star,D.nb,D.nc]
  have wp := prime_pair_primitive D.hq D.hr D.qr D.qo D.ro
    ((normZ_star _).trans D.nb) ((normZ_star _).trans D.nc) u v
  have wo : Odd (normZ W) := by rw [nW]; exact (odd_prime D.qo).pow.mul (odd_prime D.ro).pow
  have qgt : (1:ℤ)<D.q := by exact_mod_cast D.hq.one_lt
  have rgt : (1:ℤ)<D.r := by exact_mod_cast D.hr.one_lt
  have gt : 1<normZ W := by
    rw [nW]
    by_cases h : 0<u
    · apply (one_lt_pow₀ qgt h.ne').trans_le
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ rgt.le (n:=v)) (show (0:ℤ)≤(D.q:ℤ)^u by positivity)
    · rw [show u=0 by omega,pow_zero,one_mul]
      exact one_lt_pow₀ rgt (by omega)
  have free : ¬(D.p:ℤ)∣normZ W := by
    rw [nW]
    intro h
    have d : D.p∣D.q^u*D.r^v := by exact_mod_cast h
    rcases D.hp.dvd_mul.mp d with h|h
    · exact D.pq ((Nat.prime_dvd_prime_iff_eq D.hp D.hq).mp (D.hp.dvd_of_dvd_pow h))
    · exact D.pr ((Nat.prime_dvd_prime_iff_eq D.hp D.hr).mp (D.hp.dvd_of_dvd_pow h))
  rw [←nW]
  exact fourth_height D.hp D.po free (EFEComposite.pow_off_axes wp wo gt (by decide))
    (coords_four D.hp D.po f cmp)

local macro "unpack_cubed_word" : tactic =>
  `(tactic| (norm_num [words,fullWord,block,generators,exponents,profile,star_mul,star_pow,
     Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] <;> ring))

/-- The nonactive rows of the two corners differ only in the r block. -/
theorem excluded_deep_0020_0012_0201 (D : PrimeWords)
    (L : HasLayout D (profile 20 12 201)) : False := by
  obtain ⟨σ,H⟩ := signed_layout L
  have P₀ := deep_pair D (I:=profile 20 12 201) H (by decide) ((star D.b)^2)
    (by simpa [normZ_pow,normZ_star,D.nb] using ((Nat.coprime_primes D.hp D.hq).mpr D.pq).pow_right 2)
    0 2 (by decide) (by unpack_cubed_word) (by unpack_cubed_word)
  have Q₀ := (show PairSpec from ⟨false,2,0,1,0,2⟩).height D
    (I:=profile 20 12 201) (by decide) H (by decide)
  have R₀ := (show PairSpec from ⟨true,3,0,1,6,2⟩).height D
    (I:=profile 20 12 201) (by decide) H (by decide)
  let p : ℤ := D.p
  let q : ℤ := D.q
  let r : ℤ := D.r
  have p5 : 5 ≤ p := D.floor_p
  have pp : 0 < p := positive_prime D.hp
  have qp : 0 < q := positive_prime D.hq
  have rp : 0 < r := positive_prime D.hr
  have P : p^8 < 2*r^2 := by simpa [p,r] using P₀
  have Q : q^4 < 2*r^2 := by
    change q^4 < 2*(p^0*r^2) at Q₀
    simpa using Q₀
  have R : r^4 < 2*p^6*q^2 := by
    change r^4 < 2*(p^6*q^2) at R₀
    simpa only [mul_assoc] using R₀
  have RR := pow_lt_pow_left₀ R (by positivity) (by decide : (2:ℕ)≠0)
  have qscale := mul_lt_mul_of_pos_left Q (show 0<4*p^12 by positivity)
  have rb : r^6 < 8*p^12 := by
    apply lt_of_mul_lt_mul_right (a:=r^2) _ (by positivity : 0 ≤ r^2)
    linarith only [RR,qscale]
  have PP := pow_lt_pow_left₀ P (by positivity) (by decide : (3:ℕ)≠0)
  have pbound : p^12 < 64 := by
    apply lt_of_mul_lt_mul_right (a:=p^12) _ (by positivity : 0 ≤ p^12)
    linarith only [PP,rb]
  nlinarith only [pbound,pow_le_pow_left₀ (by decide : (0:ℤ)≤5) p5 12]

/-- The two corners leave one q factor and two r factors after cancellation. -/
theorem excluded_deep_0020_0102_0221 (D : PrimeWords)
    (L : HasLayout D (profile 20 102 221)) : False := by
  obtain ⟨σ,H⟩ := signed_layout L
  have P₀ := deep_pair D (I:=profile 20 102 221) H (by decide) (star D.b)
    (by simpa [normZ_star,D.nb] using (Nat.coprime_primes D.hp D.hq).mpr D.pq)
    1 2 (by decide) (by unpack_cubed_word) (by unpack_cubed_word)
  have Q₀ := (show PairSpec from ⟨false,1,2,3,4,1⟩).height D
    (I:=profile 20 102 221) (by decide) H (by decide)
  have R₀ := (show PairSpec from ⟨true,3,0,1,6,1⟩).height D
    (I:=profile 20 102 221) (by decide) H (by decide)
  let p : ℤ := D.p
  let q : ℤ := D.q
  let r : ℤ := D.r
  have p5 : 5 ≤ p := D.floor_p
  have pp : 0 < p := positive_prime D.hp
  have qp : 0 < q := positive_prime D.hq
  have rp : 0 < r := positive_prime D.hr
  have P : p^8 < 2*q*r^2 := by simpa [p,q,r,mul_assoc] using P₀
  have Q : q^4 < 2*p^4*r := by
    change q^4 < 2*(p^4*r^1) at Q₀
    simpa only [pow_one,mul_assoc] using Q₀
  have R : r^4 < 2*p^6*q := by
    change r^4 < 2*(p^6*q^1) at R₀
    simpa only [pow_one,mul_assoc] using R₀
  have PP := pow_lt_pow_left₀ P (by positivity) (by decide : (2:ℕ)≠0)
  have QQ := pow_lt_pow_left₀ Q (by positivity) (by decide : (4:ℕ)≠0)
  have A : p^10 < 8*q^3 := by
    apply lt_of_mul_lt_mul_right (a:=p^6) _ (by positivity : 0 ≤ p^6)
    linarith only [PP,mul_lt_mul_of_pos_left R (show 0<4*q^2 by positivity)]
  have B : q^15 < 32*p^22 := by
    apply lt_of_mul_lt_mul_right (a:=q) _ qp.le
    linarith only [QQ,mul_lt_mul_of_pos_left R (show 0<16*p^16 by positivity)]
  have AA := pow_lt_pow_left₀ A (by positivity) (by decide : (5:ℕ)≠0)
  have pb : p^28 < 1048576 := by
    apply lt_of_mul_lt_mul_right (a:=p^22) _ (by positivity : 0 ≤ p^22)
    linarith only [AA,mul_lt_mul_of_pos_left B (show (0:ℤ)<32768 by decide)]
  nlinarith only [pb,pow_le_pow_left₀ (by decide : (0:ℤ)≤5) p5 28]

/-- When all three markers are on one edge, the modulus p⁴ and both
simple-prime squares compare the very same pair of physical corners. -/
theorem excluded_deep_0020_0210_0212 (D : PrimeWords)
    (L : HasLayout D (profile 20 210 212)) : False := by
  obtain ⟨σ,H⟩ := signed_layout L
  have P₀ := deep_pair D (I:=profile 20 210 212) H (by decide) 1
    (by simp [normZ_eq]) 2 2 (by decide) (by unpack_cubed_word) (by unpack_cubed_word)
  have Q₀ := (show PairSpec from ⟨false,2,0,1,6,0⟩).height D
    (I:=profile 20 210 212) (by decide) H (by decide)
  have R₀ := (show PairSpec from ⟨true,2,0,1,6,0⟩).height D
    (I:=profile 20 210 212) (by decide) H (by decide)
  let p : ℤ := D.p
  let q : ℤ := D.q
  let r : ℤ := D.r
  have p5 : 5 ≤ p := D.floor_p
  have pp : 0 < p := positive_prime D.hp
  have qp : 0 < q := positive_prime D.hq
  have rp : 0 < r := positive_prime D.hr
  have P : p^8 < 2*q^2*r^2 := by simpa [p,q,r,mul_assoc] using P₀
  have Q : q^4 < 2*p^6 := by
    change q^4 < 2*(p^6*r^0) at Q₀
    simpa using Q₀
  have R : r^4 < 2*p^6 := by
    change r^4 < 2*(p^6*q^0) at R₀
    simpa using R₀
  have PP := pow_lt_pow_left₀ P (by positivity) (by decide : (2:ℕ)≠0)
  have qr := mul_lt_mul_of_pos_right Q (show 0<r^4 by positivity)
  have pr := mul_lt_mul_of_pos_left R (show 0<2*p^6 by positivity)
  have pb : p^4 < 16 := by
    apply lt_of_mul_lt_mul_right (a:=p^12) _ (by positivity : 0 ≤ p^12)
    linarith only [PP,qr,pr]
  nlinarith only [pb,pow_le_pow_left₀ (by decide : (0:ℤ)≤5) p5 4]

#print axioms deep_pair
#print axioms excluded_deep_0020_0012_0201
#print axioms excluded_deep_0020_0102_0221
#print axioms excluded_deep_0020_0210_0212
end ThreePrimeResidual.CubedContent.Coupled
