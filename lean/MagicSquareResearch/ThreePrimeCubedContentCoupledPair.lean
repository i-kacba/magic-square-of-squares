import MagicSquareResearch.ThreePrimeCubedContentCoupledSigns
import MagicSquareResearch.ThreePrimeCubedContentNormalize
import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! Pairwise height bounds from any two retained cubed words at a simple
prime square. Both modulus choices use the same signed board. -/
namespace ThreePrimeResidual.CubedContent.Coupled
open MagicSquareCenter Physical StageTwo FullPrime ContentCensus
open Physical.Binary.ThreeBlock

def activeRow (atR : Bool) : Fin 3 := if atR then 2 else 1
def otherRow (atR : Bool) : Fin 3 := if atR then 1 else 2
def activePrime (D : PrimeWords) (atR : Bool) := if atR then D.r else D.q
def otherPrime (D : PrimeWords) (atR : Bool) := if atR then D.q else D.r
private def activeGen (D : PrimeWords) (atR : Bool) := if atR then D.c else D.b
private def otherGen (D : PrimeWords) (atR : Bool) := if atR then D.b else D.c

private theorem word_split (D : PrimeWords) (I : Indices) (b : Bool) (j : Fin 4) :
    words D I j = block (activeGen D b) 2 (I j (activeRow b)) *
      (block D.a 6 (I j 0) * block (otherGen D b) 2 (I j (otherRow b))) := by
  cases b
  · change block D.a 6 (I j 0)*block D.b 2 (I j 1)*block D.c 2 (I j 2) =
      block D.b 2 (I j 1)*(block D.a 6 (I j 0)*block D.c 2 (I j 2))
    ac_rfl
  · change block D.a 6 (I j 0)*block D.b 2 (I j 1)*block D.c 2 (I j 2) =
      block D.c 2 (I j 2)*(block D.a 6 (I j 0)*block D.b 2 (I j 1))
    ac_rfl

theorem simple_star_dvd (D : PrimeWords) {I : Indices} (b : Bool) {m : Fin 4}
    (middle : I m (activeRow b)=1) :
    ((activePrime D b:ℤ)^2) ∣ offset (words D I m) := by
  have H : normZ (activeGen D b)=(activePrime D b:ℤ) := by
    cases b
    · exact D.nb
    · exact D.nc
  have E : block (activeGen D b) 2 1 = (activePrime D b:G) := by
    norm_num [block]
    rw [←Int.cast_natCast,←H,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  apply rational_square_divides_offset
  rw [word_split D I b m,middle,E]
  exact dvd_mul_right _ _

private def flipFor (I : Indices) (atR : Bool) : Fin 4 → Bool :=
  fun j => decide (I j (activeRow atR)=0)

private def commonBlock (z : G) (n a b : ℕ) :=
  z^(min a b)*(star z)^(min (n-a) (n-b))

private def pickSide (z : G) (a b : ℕ) := if b≤a then z else star z

def delta (a b : ℕ) := max a b-min a b

private theorem split_block (z : G) {n a b : ℕ} (ha : a≤n) (hb : b≤n) :
    block z n a = commonBlock z n a b * pickSide z a b ^ delta a b ∧
    block z n b = commonBlock z n a b * star (pickSide z a b ^ delta a b) := by
  by_cases h : b≤a
  · have hAdd : b+(a-b)=a := by omega
    have hOther : (n-a)+(a-b)=n-b := by omega
    have nat : n-a≤n-b := by omega
    simp only [block,commonBlock,pickSide,if_pos h,delta,min_eq_right h,max_eq_left h,
      min_eq_left nat,star_pow]
    constructor
    · rw [show z^a = z^b*z^(a-b) by rw [←pow_add,hAdd]]
      ac_rfl
    · rw [show (star z)^(n-b)=(star z)^(n-a)*(star z)^(a-b) by
        rw [←pow_add,hOther]]
      ac_rfl
  · have ab : a≤b := by omega
    have hAdd : a+(b-a)=b := by omega
    have hOther : (n-b)+(b-a)=n-a := by omega
    have nat : n-b≤n-a := by omega
    simp only [block,commonBlock,pickSide,if_neg h,delta,min_eq_left ab,max_eq_right ab,
      min_eq_right nat,star_pow,star_star]
    constructor
    · rw [show (star z)^(n-a)=(star z)^(n-b)*(star z)^(b-a) by
        rw [←pow_add,hOther]]
      ac_rfl
    · rw [show z^b = z^a*z^(b-a) by rw [←pow_add]; congr 1 <;> omega]
      ac_rfl

private theorem block_units {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (ne : s≠t) {z : G}
    (N : normZ z=t) (f : G →+* ZMod (s^2)) (n a b : ℕ) :
    IsUnit (f (commonBlock z n a b)) := by
  obtain ⟨U,V⟩ := norm_units hs ht ne N f
  simp only [commonBlock,map_mul,map_pow]
  exact (U.pow _).mul (V.pow _)

private theorem compare_cancel {s : ℕ} (f : G →+* ZMod (s^2)) {B V : G}
    (U : IsUnit (f B)) (Z : f (star B)^2=0) {a b : ℤ}
    (H : PM ((b:ZMod (s^2))*(offset (B*V):ZMod (s^2)))
      ((a:ZMod (s^2))*(offset (B*star V):ZMod (s^2)))) :
    PM ((b:ZMod (s^2))*f (V^2)) ((a:ZMod (s^2))*f (star (V^2))) := by
  have F (z : G) : diff f (B*z)=f (z^2)*f B^2 := by
    simp only [diff,star_mul,map_mul,map_pow,mul_pow,Z,mul_zero,sub_zero]
    ring
  have K : PM ((b:ZMod (s^2))*diff f (B*V)) ((a:ZMod (s^2))*diff f (B*star V)) := by
    simp only [diff_eq]
    rcases H with E|E
    · left; linear_combination f (⟨0,2⟩:G)*E
    · right; linear_combination f (⟨0,2⟩:G)*E
  rw [F,F,←star_pow] at K
  apply pm_cancel (U.pow 2)
  simpa only [mul_assoc] using K

private theorem pure_height {s : ℕ} (hp : s.Prime) (po : s % 2 = 1)
    (f : G →+* ZMod (s^2)) {V : G} (free : ¬(s:ℤ) ∣ normZ V)
    (axes : (V^2).re≠0 ∧ (V^2).im≠0) (H : PM (f (V^2)) (f (star (V^2)))) :
    (s:ℤ)^4 < 2*normZ V := by
  have E := edge_height hp po free axes (diff_coords hp po f H)
  obtain ⟨n,N⟩ := (odd_prime po).pow (n:=4)
  omega

private theorem skew_height {s : ℕ} (hs : s.Prime) (s5 : 5 ≤ s) (po : s%2=1)
    (f : G →+* ZMod (s^2)) {V : G} (odd : Odd (normZ V))
    (axes : (V^2).re≠0 ∧ (V^2).im≠0)
    (H : PM (f (V^2)) (2*f (star (V^2))) ∨ PM (f (star (V^2))) (2*f (V^2))) :
    6*(s:ℤ)^2 < (normZ V)^2 := by
  have N : normZ (V^2)=(normZ V)^2 := normZ_pow _ _
  by_contra! h
  rcases H with E|E
  · exact StageSeven.no_small_skew_component hs s5 po f (z:=star (V^2)) odd
      ((normZ_star _).trans N)
      ⟨by simpa only [Zsqrtd.re_star] using axes.1,
        by simpa only [Zsqrtd.im_star,neg_ne_zero] using axes.2⟩
      (by simpa only [star_star] using E) h
  · exact StageSeven.no_small_skew_component hs s5 po f odd N axes E h

structure PairSpec where
  atR : Bool
  m : Fin 4
  i : Fin 4
  j : Fin 4
  u : ℕ
  v : ℕ

private def PairSpec.orientedIndices (P : PairSpec) (I : Indices) :=
  flipColumns I (flipFor I P.atR)

def PairSpec.Valid (P : PairSpec) (I : Indices) : Prop :=
  let J := P.orientedIndices I
  I P.m (activeRow P.atR)=1 ∧ P.i≠P.m ∧ P.j≠P.m ∧
  J P.i (activeRow P.atR)=2 ∧ J P.j (activeRow P.atR)=2 ∧
  P.u=delta (J P.i 0) (J P.j 0) ∧
  P.v=delta (J P.i (otherRow P.atR)) (J P.j (otherRow P.atR)) ∧ 0<P.u+P.v

instance (P : PairSpec) (I : Indices) : Decidable (P.Valid I) := by
  unfold PairSpec.Valid
  infer_instance

/-- Cancel the unit common factor in two retained words and use their
actual multiplicities. This bound applies at either simple prime. -/
theorem PairSpec.height (P : PairSpec) (D : PrimeWords) {I : Indices} (range : InRange I)
    {σ : Fin 4 → Bool} (L : Both (signedOffsets (words D I) σ)) (valid : P.Valid I) :
    let N := (D.p:ℤ)^P.u*(otherPrime D P.atR:ℤ)^P.v
    if skew P.m P.i P.j then 6*(activePrime D P.atR:ℤ)^2<N^2
    else (activePrime D P.atR:ℤ)^4 < 2*N := by
  obtain ⟨mid,ih,jh,ai,aj,eu,ev,npos⟩ := valid
  let b := P.atR
  let s := activePrime D b
  let t := otherPrime D b
  let Q := activeGen D b
  let R := otherGen D b
  let J := P.orientedIndices I
  let x := J P.i 0
  let y := J P.j 0
  let z := J P.i (otherRow b)
  let w := J P.j (otherRow b)
  let U := pickSide D.a x y
  let V := pickSide R z w
  let T := U^P.u*V^P.v
  let B := Q^2*(commonBlock D.a 6 x y*commonBlock R 2 z w)
  have ss : s.Prime := by
    cases h : P.atR
    · simpa [s,activePrime,b,h] using D.hq
    · simpa [s,activePrime,b,h] using D.hr
  have tt : t.Prime := by
    cases h : P.atR
    · simpa [t,otherPrime,b,h] using D.hr
    · simpa [t,otherPrime,b,h] using D.hq
  have so : s % 2 = 1 := by
    cases h : P.atR
    · simpa [s,activePrime,b,h] using D.qo
    · simpa [s,activePrime,b,h] using D.ro
  have tOdd : t % 2 = 1 := by
    cases h : P.atR
    · simpa [t,otherPrime,b,h] using D.ro
    · simpa [t,otherPrime,b,h] using D.qo
  have st : s≠t := by
    cases h : P.atR
    · simpa [s,t,activePrime,otherPrime,b,h] using D.qr
    · simpa [s,t,activePrime,otherPrime,b,h] using D.qr.symm
  have sp : s≠D.p := by
    cases h : P.atR
    · simpa [s,activePrime,b,h] using D.pq.symm
    · simpa [s,activePrime,b,h] using D.pr.symm
  have pt : D.p≠t := by
    cases h : P.atR
    · simpa [t,otherPrime,b,h] using D.pr
    · simpa [t,otherPrime,b,h] using D.pq
  have nQ : normZ Q=s := by
    cases h : P.atR
    · simpa [Q,s,activeGen,activePrime,b,h] using D.nb
    · simpa [Q,s,activeGen,activePrime,b,h] using D.nc
  have nR : normZ R=t := by
    cases h : P.atR
    · simpa [R,t,otherGen,otherPrime,b,h] using D.nc
    · simpa [R,t,otherGen,otherPrime,b,h] using D.nb
  have s5 : 5 ≤ s := by
    cases h : P.atR
    · simpa [s,b,activePrime,h] using (show 5 ≤ D.q by exact_mod_cast D.floor_q)
    · simpa [s,b,activePrime,h] using (show 5 ≤ D.r by exact_mod_cast D.floor_r)
  have nU : normZ U=D.p := by unfold U pickSide; split <;> simp [normZ_star,D.na]
  have nV : normZ V=t := by unfold V pickSide; split <;> simp [normZ_star,nR]
  have nT : normZ T=(D.p:ℤ)^P.u*(t:ℤ)^P.v := by simp [T,normZ_mul,normZ_pow,nU,nV]
  have RR : InRange J := flipColumns_range range _
  have x6 : x≤6 := RR P.i 0
  have y6 : y≤6 := RR P.j 0
  have z2 : z≤2 := by
    cases h : P.atR
    · simpa [z,b,otherRow,h] using (show J P.i 2 ≤ 2 from RR P.i 2)
    · simpa [z,b,otherRow,h] using (show J P.i 1 ≤ 2 from RR P.i 1)
  have w2 : w≤2 := by
    cases h : P.atR
    · simpa [w,b,otherRow,h] using (show J P.j 2 ≤ 2 from RR P.j 2)
    · simpa [w,b,otherRow,h] using (show J P.j 1 ≤ 2 from RR P.j 1)
  obtain ⟨H₁,H₂⟩ := split_block D.a x6 y6
  obtain ⟨H₃,H₄⟩ := split_block R z2 w2
  have eu' : P.u=delta x y := eu
  have ev' : P.v=delta z w := ev
  change J P.i (activeRow b)=2 at ai
  change J P.j (activeRow b)=2 at aj
  have factI : ContentCensus.conjugate (flipFor I b P.i) (words D I P.i)=B*T := by
    rw [←flipColumns_word D range (flipFor I b) P.i]
    change words D J P.i=_
    rw [word_split D J b P.i,ai]
    change block Q 2 2*(block D.a 6 x*block R 2 z)=_
    rw [H₁,H₃]
    simp only [B,T,U,V,block,Nat.sub_self,pow_zero,mul_one,eu',ev']
    ac_rfl
  have factJ : ContentCensus.conjugate (flipFor I b P.j) (words D I P.j)=B*star T := by
    rw [←flipColumns_word D range (flipFor I b) P.j]
    change words D J P.j=_
    rw [word_split D J b P.j,aj]
    change block Q 2 2*(block D.a 6 y*block R 2 w)=_
    rw [H₂,H₄]
    simp only [B,T,U,V,block,Nat.sub_self,pow_zero,mul_one,star_mul,eu',ev']
    ac_rfl
  obtain ⟨F⟩ := component ss so ((normZ_star _).trans nQ)
  have unit : IsUnit (F.f B) := by
    simp only [B,map_mul,map_pow]
    exact ((by simpa only [star_star] using F.other : IsUnit (F.f Q)).pow 2).mul
      ((block_units ss D.hp sp D.na F.f 6 x y).mul (block_units ss tt st nR F.f 2 z w))
  have kill : F.f (star B)^2=0 := by
    simp only [B,star_mul,star_pow,map_mul,map_pow,mul_pow,F.kill,
      zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  have dcast : (↑(s^2):ℤ) ∣ offset (words D I P.m) := by
    rw [Nat.cast_pow]
    exact simple_star_dvd D b mid
  have E := pair_projection (m:=P.m) (i:=P.i) (j:=P.j) L dcast (flipFor I b P.i) (flipFor I b P.j)
  rw [factI,factJ] at E
  have cmp := compare_cancel F.f unit kill E
  have vp := prime_pair_primitive D.hp tt pt D.po tOdd nU nV P.u P.v
  have odd : Odd (normZ T) := by rw [nT]; exact (odd_prime D.po).pow.mul (odd_prime tOdd).pow
  have Qp : (1:ℤ)<D.p := by exact_mod_cast D.hp.one_lt
  have Rp : (1:ℤ)<t := by exact_mod_cast tt.one_lt
  have gt : 1<normZ T := by
    rw [nT]
    by_cases h : 0<P.u
    · apply (one_lt_pow₀ Qp h.ne').trans_le
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ Rp.le (n:=P.v))
          (show (0:ℤ) ≤ (D.p:ℤ)^P.u by positivity)
    · rw [show P.u=0 by omega,pow_zero,one_mul]
      exact one_lt_pow₀ Rp (by omega)
  have axes := EFEComposite.pow_off_axes vp odd gt (by decide : (0:ℕ)<2)
  have free : ¬(s:ℤ) ∣ normZ T := by
    rw [nT]
    intro h
    have d : s∣D.p^P.u*t^P.v := by exact_mod_cast h
    have bad : s∣D.p ∨ s∣t := (ss.dvd_mul.mp d).imp ss.dvd_of_dvd_pow ss.dvd_of_dvd_pow
    exact bad.elim (fun h => sp ((Nat.prime_dvd_prime_iff_eq ss D.hp).mp h))
      (fun h => st ((Nat.prime_dvd_prime_iff_eq ss tt).mp h))
  change if skew P.m P.i P.j then 6*(s:ℤ)^2 < ((D.p:ℤ)^P.u*t^P.v)^2
    else (s:ℤ)^4 < 2*((D.p:ℤ)^P.u*t^P.v)
  rw [←nT]
  obtain Iw|Iw := weight_choices ih <;> obtain Jw|Jw := weight_choices jh <;>
    simp [skew,Iw,Jw] at cmp ⊢
  · exact pure_height ss so F.f free axes (by simpa only [map_pow,star_pow] using cmp)
  · exact skew_height ss s5 so F.f odd axes (Or.inr (by simpa only [map_pow,star_pow] using pm_symm cmp))
  · exact skew_height ss s5 so F.f odd axes (Or.inl (by simpa only [map_pow,star_pow] using cmp))
  · have u := EFEExceptional.two_unit ss so
    apply pure_height ss so F.f free axes
    apply pm_cancel u
    simpa only [map_pow,star_pow,mul_comm] using cmp

#print axioms simple_star_dvd
#print axioms PairSpec.height
end ThreePrimeResidual.CubedContent.Coupled
