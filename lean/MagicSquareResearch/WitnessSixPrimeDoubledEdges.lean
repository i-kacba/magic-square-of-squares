import MagicSquareResearch.WitnessSixPrimeMixedDouble
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Six simple split primes with both physical edge directions doubled. -/
namespace MagicSquareCenter.Witness.SixPrimeDoubledEdges

open ThreePrimeResidual ThreePrimeResidual.Physical

abbrev Row := FivePrimeThreeStars.Row

def raw (P Q R S T U : G) : Fin 4 → G :=
  ![(P*star P)*Q^2*R^2*S^2*T^2*U^2,
    P^2*(Q*star Q)*R^2*S^2*(star T)^2*(star U)^2,
    (star P)^2*(star Q)^2*((R*star R)*(S*star S))*T^2*(star U)^2,
    (star P)^2*Q^2*R^2*(star S)^2*((T*star T)*(U*star U))]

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

theorem edge_equations {P Q R S T U : Row} {a b : ℤ}
    (h : Aligned P Q R S T U a b) {M : Type*} [CommRing M] (f : G →+* M) :
    let w := fun j => diff f (raw P.z Q.z R.z S.z T.z U.z j)
    (w 2=0 → w 1= -w 0 ∧ w 3=2*w 0) ∧
    (w 3=0 → w 1=w 0 ∧ w 2=2*w 0) := by
  obtain ⟨C,D⟩ := layout h f
  constructor
  · intro z
    constructor
    · linear_combination z-C
    · linear_combination D+C-z
  · intro z
    constructor
    · linear_combination D-z
    · linear_combination C+D-z

private theorem units_for (a b : Row) (ne : a.n≠b.n) (f : G →+* ZMod (a.n^2)) :
    IsUnit (f b.z) ∧ IsUnit (f (star b.z)) := norm_units a.prime b.prime ne b.norm f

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

def leftBlock (P Q T U : G) : G := star P*Q*T^2*U^2
def rightBlock (P Q R S : G) : G := P*Q*R^2*S^2

private def leftFactor {M : Type*} [CommRing M] (f : G →+* M) (P Q R S : G) : M :=
  f (star P)^2*f (star Q)^2*f (star R)^4*f (star S)^4

private def rightFactor {M : Type*} [CommRing M] (f : G →+* M) (P Q T U : G) : M :=
  f P^2*f (star Q)^2*f (star T)^4*f (star U)^4

private theorem left_comparison {M : Type*} [CommRing M] (f : G →+* M) (P Q R S T U : G)
    (kill : f R^2=0 ∨ f S^2=0) :
    let H := (leftBlock P Q T U)^2
    let K := leftFactor f P Q R S
    diff f (raw P Q R S T U 0)= -(f (star H)*K) ∧
    diff f (raw P Q R S T U 1)= -(f H*K) ∧
    diff f (raw P Q R S T U 2)=0 := by
  rcases kill with h|h
  all_goals
    have H : _ := congrArg (fun x : M => x^2) h
    simp only [←pow_mul,zero_pow (by decide : 2≠0)] at H
    constructor
    · simp [raw,diff,leftBlock,leftFactor,star_mul,star_pow,star_star,
        map_mul,map_pow,mul_pow,←pow_mul,h,H] <;> ring
    constructor
    · simp [raw,diff,leftBlock,leftFactor,star_mul,star_pow,star_star,
        map_mul,map_pow,mul_pow,←pow_mul,h,H] <;> ring
    · simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,h]

private theorem right_comparison {M : Type*} [CommRing M] (f : G →+* M) (P Q R S T U : G)
    (kill : f T^2=0 ∨ f U^2=0) :
    let H := (rightBlock P Q R S)^2
    let K := rightFactor f P Q T U
    diff f (raw P Q R S T U 0)= -(f (star H)*K) ∧
    diff f (raw P Q R S T U 1)= f H*K ∧
    diff f (raw P Q R S T U 3)=0 := by
  rcases kill with h|h
  all_goals
    have H : _ := congrArg (fun x : M => x^2) h
    simp only [←pow_mul,zero_pow (by decide : 2≠0)] at H
    constructor
    · simp [raw,diff,rightBlock,rightFactor,star_mul,star_pow,star_star,
        map_mul,map_pow,mul_pow,←pow_mul,h,H] <;> ring
    constructor
    · simp [raw,diff,rightBlock,rightFactor,star_mul,star_pow,star_star,
        map_mul,map_pow,mul_pow,←pow_mul,h,H] <;> ring
    · simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,h]

private theorem left_divides {A P Q R S T U : Row} {a b : ℤ} (f : G →+* ZMod (A.n^2))
    (kill : f R.z^2=0 ∨ f S.z^2=0)
    (unit : IsUnit (leftFactor f P.z Q.z R.z S.z)) (h : Aligned P Q R S T U a b) :
    (↑(A.n^2):ℤ) ∣ ((leftBlock P.z Q.z T.z U.z)^2).re := by
  obtain ⟨L0,L1,L2⟩ := left_comparison f P.z Q.z R.z S.z T.z U.z kill
  have E := ((edge_equations h f).1 L2).1
  dsimp only at E
  rw [L0,L1] at E
  apply real_divides A f _
  apply unit.mul_left_inj.mp
  linear_combination -E

private theorem right_divides {A P Q R S T U : Row} {a b : ℤ} (f : G →+* ZMod (A.n^2))
    (kill : f T.z^2=0 ∨ f U.z^2=0)
    (unit : IsUnit (rightFactor f P.z Q.z T.z U.z)) (h : Aligned P Q R S T U a b) :
    (↑(A.n^2):ℤ) ∣ ((rightBlock P.z Q.z R.z S.z)^2).re := by
  obtain ⟨L0,L1,L3⟩ := right_comparison f P.z Q.z R.z S.z T.z U.z kill
  have E := ((edge_equations h f).2 L3).1
  dsimp only at E
  rw [L0,L1] at E
  apply real_divides A f _
  apply unit.mul_left_inj.mp
  linear_combination E

theorem left_at_r {P Q R S T U : Row} {a b : ℤ}
    (rp : R.n≠P.n) (rq : R.n≠Q.n) (rs : R.n≠S.n)
    (h : Aligned P Q R S T U a b) :
    (↑(R.n^2):ℤ) ∣ ((leftBlock P.z Q.z T.z U.z)^2).re := by
  obtain ⟨⟨f,kill,uA⟩⟩ := component R.prime R.odd R.norm
  exact left_divides f (Or.inl kill)
    (((((units_for R P rp f).2.pow 2).mul ((units_for R Q rq f).2.pow 2)).mul
      (uA.pow 4)).mul ((units_for R S rs f).2.pow 4)) h

theorem left_at_s {P Q R S T U : Row} {a b : ℤ}
    (sp : S.n≠P.n) (sq : S.n≠Q.n) (sr : S.n≠R.n)
    (h : Aligned P Q R S T U a b) :
    (↑(S.n^2):ℤ) ∣ ((leftBlock P.z Q.z T.z U.z)^2).re := by
  obtain ⟨⟨f,kill,uA⟩⟩ := component S.prime S.odd S.norm
  exact left_divides f (Or.inr kill)
    (((((units_for S P sp f).2.pow 2).mul ((units_for S Q sq f).2.pow 2)).mul
      ((units_for S R sr f).2.pow 4)).mul (uA.pow 4)) h

theorem right_at_t {P Q R S T U : Row} {a b : ℤ}
    (tp : T.n≠P.n) (tq : T.n≠Q.n) (tu : T.n≠U.n)
    (h : Aligned P Q R S T U a b) :
    (↑(T.n^2):ℤ) ∣ ((rightBlock P.z Q.z R.z S.z)^2).re := by
  obtain ⟨⟨f,kill,uA⟩⟩ := component T.prime T.odd T.norm
  exact right_divides f (Or.inl kill)
    (((((units_for T P tp f).1.pow 2).mul ((units_for T Q tq f).2.pow 2)).mul
      (uA.pow 4)).mul ((units_for T U tu f).2.pow 4)) h

theorem right_at_u {P Q R S T U : Row} {a b : ℤ}
    (up : U.n≠P.n) (uq : U.n≠Q.n) (ut : U.n≠T.n)
    (h : Aligned P Q R S T U a b) :
    (↑(U.n^2):ℤ) ∣ ((rightBlock P.z Q.z R.z S.z)^2).re := by
  obtain ⟨⟨f,kill,uA⟩⟩ := component U.prime U.odd U.norm
  exact right_divides f (Or.inr kill)
    (((((units_for U P up f).1.pow 2).mul ((units_for U Q uq f).2.pow 2)).mul
      ((units_for U T ut f).2.pow 4)).mul (uA.pow 4)) h

theorem inversion {P Q R S T U : Row} {a b : ℤ}
    (tp : T.n≠P.n) (tq : T.n≠Q.n) (tu : T.n≠U.n) (up : U.n≠P.n) (uq : U.n≠Q.n)
    (h : Aligned P Q R S T U a b)
    (pr : EFEComposite.Primitive (rightBlock P.z Q.z R.z S.z)) :
    let G₀ := rightBlock P.z Q.z R.z S.z
    ((T.n:ℤ)^2 ∣ G₀.re+G₀.im ∨ (T.n:ℤ)^2 ∣ G₀.re-G₀.im) ∧
    ((U.n:ℤ)^2 ∣ G₀.re+G₀.im ∨ (U.n:ℤ)^2 ∣ G₀.re-G₀.im) := by
  exact ⟨SixPrimeMixedDouble.real_lines T.prime T.odd pr
      (by simpa only [Nat.cast_pow] using right_at_t tp tq tu h),
    SixPrimeMixedDouble.real_lines U.prime U.odd pr
      (by simpa only [Nat.cast_pow] using right_at_u up uq tu.symm h)⟩

private theorem field_component (A : Row) [Fact A.n.Prime] :
    ∃ f : G →+* ZMod A.n, f A.z=0 ∧ IsUnit (f (star A.z)) ∧
      ∀ B : Row, A.n≠B.n → IsUnit (f B.z) ∧ IsUnit (f (star B.z)) := by
  obtain ⟨⟨f,k,u⟩⟩ := component A.prime A.odd A.norm
  let red : ZMod (A.n^2) →+* ZMod A.n := ZMod.castHom (dvd_pow_self _ (by decide : 2≠0)) _
  refine ⟨red.comp f,?_,u.map red,?_⟩
  · change red (f A.z)=0
    by_contra nz
    exact pow_ne_zero 2 nz (by simpa only [map_pow,map_zero] using congrArg red k)
  · intro B ne
    obtain ⟨l,r⟩ := units_for A B ne f
    exact ⟨l.map red,r.map red⟩

private theorem two_comparison {A : Row} [Fact A.n.Prime] (f : G →+* ZMod A.n) (a b : G)
    (az : f a=0) (au : f (star a)≠0) (bz : f b=0 ∨ f (star b)=0)
    (h : diff f b=2*diff f a) : A.n%8=1 := by
  have p2 : A.n≠2 := by have := A.odd; omega
  let I : G := ⟨0,1⟩
  have i2 : f I^2 = -1 := by rw [←map_pow,show I^2= -1 by decide,map_neg,map_one]
  have sq : IsSquare (-1 : ZMod A.n) := ⟨f I,by simpa [pow_two] using i2.symm⟩
  have p4 := ZMod.exists_sq_eq_neg_one_iff.mp sq
  rcases bz with z|z
  · have H : (f (star b))^2 = 2*(f (star a))^2 := by
      simp only [diff,map_pow,az,z,zero_pow (by decide : 2≠0),zero_sub] at h
      linear_combination -h
    have s2 : IsSquare (2 : ZMod A.n) := by
      refine ⟨f (star b) / f (star a),?_⟩
      rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero 2 au),H]
    have := (ZMod.exists_sq_eq_two_iff p2).mp s2
    omega
  · have H : (f b)^2 = -2*(f (star a))^2 := by
      simp only [diff,map_pow,az,z,zero_pow (by decide : 2≠0),zero_sub,sub_zero] at h
      linear_combination h
    have s2 : IsSquare (-2 : ZMod A.n) := by
      refine ⟨f b / f (star a),?_⟩
      rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero 2 au),H]
    have := (ZMod.exists_sq_eq_neg_two_iff p2).mp s2
    omega

theorem mod_eight_at_r {P Q R S T U : Row} {a b : ℤ}
    (rp : R.n≠P.n) (rq : R.n≠Q.n) (rs : R.n≠S.n)
    (rt : R.n≠T.n) (ru : R.n≠U.n)
    (h : Aligned P Q R S T U a b) : R.n%8=1 := by
  let _ : Fact R.n.Prime := ⟨R.prime⟩
  obtain ⟨f,k,ua,v⟩ := field_component R
  let w := raw P.z Q.z R.z S.z T.z U.z
  have a0 : f (w 0)=0 := by simp [w,raw,map_mul,map_pow,k]
  have au : IsUnit (f (star (w 0))) := by
    simp only [w,raw,Matrix.cons_val_zero,star_mul,star_star,star_pow,map_mul,map_pow]
    exact (((v U ru).2.pow 2).mul (((v T rt).2.pow 2).mul (((v S rs).2.pow 2).mul ((ua.pow 2).mul (((v Q rq).2.pow 2).mul ((v P rp).1.mul (v P rp).2))))))
  have z : diff f (w 2)=0 := by
    simp [w,raw,diff,star_mul,star_star,star_pow,map_mul,map_pow,mul_pow,←pow_mul,k]
  apply two_comparison (A:=R) f (w 0) (w 3) a0 au.ne_zero
  · apply Or.inl
    simp [w,raw,star_mul,star_star,star_pow,map_mul,map_pow,k]
  · exact ((edge_equations h f).1 z).2

theorem mod_eight_at_s {P Q R S T U : Row} {a b : ℤ}
    (sp : S.n≠P.n) (sq : S.n≠Q.n) (sr : S.n≠R.n)
    (st : S.n≠T.n) (su : S.n≠U.n)
    (h : Aligned P Q R S T U a b) : S.n%8=1 := by
  let _ : Fact S.n.Prime := ⟨S.prime⟩
  obtain ⟨f,k,ua,v⟩ := field_component S
  let w := raw P.z Q.z R.z S.z T.z U.z
  have a0 : f (w 0)=0 := by simp [w,raw,map_mul,map_pow,k]
  have au : IsUnit (f (star (w 0))) := by
    simp only [w,raw,Matrix.cons_val_zero,star_mul,star_star,star_pow,map_mul,map_pow]
    exact (((v U su).2.pow 2).mul (((v T st).2.pow 2).mul ((ua.pow 2).mul (((v R sr).2.pow 2).mul (((v Q sq).2.pow 2).mul ((v P sp).1.mul (v P sp).2))))))
  have z : diff f (w 2)=0 := by
    simp [w,raw,diff,star_mul,star_star,star_pow,map_mul,map_pow,mul_pow,←pow_mul,k]
  apply two_comparison (A:=S) f (w 0) (w 3) a0 au.ne_zero
  · apply Or.inr
    simp [w,raw,star_mul,star_star,star_pow,map_mul,map_pow,k]
  · exact ((edge_equations h f).1 z).2

theorem mod_eight_at_t {P Q R S T U : Row} {a b : ℤ}
    (tp : T.n≠P.n) (tq : T.n≠Q.n) (tr : T.n≠R.n)
    (ts : T.n≠S.n) (tu : T.n≠U.n)
    (h : Aligned P Q R S T U a b) : T.n%8=1 := by
  let _ : Fact T.n.Prime := ⟨T.prime⟩
  obtain ⟨f,k,ua,v⟩ := field_component T
  let w := raw P.z Q.z R.z S.z T.z U.z
  have a0 : f (w 0)=0 := by simp [w,raw,map_mul,map_pow,k]
  have au : IsUnit (f (star (w 0))) := by
    simp only [w,raw,Matrix.cons_val_zero,star_mul,star_star,star_pow,map_mul,map_pow]
    exact (((v U tu).2.pow 2).mul ((ua.pow 2).mul (((v S ts).2.pow 2).mul (((v R tr).2.pow 2).mul (((v Q tq).2.pow 2).mul ((v P tp).1.mul (v P tp).2))))))
  have z : diff f (w 3)=0 := by
    simp [w,raw,diff,star_mul,star_star,star_pow,map_mul,map_pow,mul_pow,←pow_mul,k]
  apply two_comparison (A:=T) f (w 0) (w 2) a0 au.ne_zero
  · apply Or.inl
    simp [w,raw,star_mul,star_star,star_pow,map_mul,map_pow,k]
  · exact ((edge_equations h f).2 z).2

theorem mod_eight_at_u {P Q R S T U : Row} {a b : ℤ}
    (up : U.n≠P.n) (uq : U.n≠Q.n) (ur : U.n≠R.n)
    (us : U.n≠S.n) (ut : U.n≠T.n)
    (h : Aligned P Q R S T U a b) : U.n%8=1 := by
  let _ : Fact U.n.Prime := ⟨U.prime⟩
  obtain ⟨f,k,ua,v⟩ := field_component U
  let w := raw P.z Q.z R.z S.z T.z U.z
  have a0 : f (w 0)=0 := by simp [w,raw,map_mul,map_pow,k]
  have au : IsUnit (f (star (w 0))) := by
    simp only [w,raw,Matrix.cons_val_zero,star_mul,star_star,star_pow,map_mul,map_pow]
    exact ((ua.pow 2).mul (((v T ut).2.pow 2).mul (((v S us).2.pow 2).mul (((v R ur).2.pow 2).mul (((v Q uq).2.pow 2).mul ((v P up).1.mul (v P up).2))))))
  have z : diff f (w 3)=0 := by
    simp [w,raw,diff,star_mul,star_star,star_pow,map_mul,map_pow,mul_pow,←pow_mul,k]
  apply two_comparison (A:=U) f (w 0) (w 2) a0 au.ne_zero
  · apply Or.inr
    simp [w,raw,star_mul,star_star,star_pow,map_mul,map_pow,k]
  · exact ((edge_equations h f).2 z).2

private theorem small_edge {n : ℕ} (p : n.Prime) (m : n%8=1) (r : n≠17) (s : n≠41)
    (lt : n<89) : n=73 := by
  have E : ∀ i : Fin 89, i.val.Prime → i.val%8=1 → i.val≠17 → i.val≠41 → i.val=73 := by
    decide +kernel
  exact E ⟨n,lt⟩ p m r s

/-- All orientations at the four fixed norms, with no bound assumed on T or U. -/
theorem localized_fibre {P Q R S T U : Row} {a b : ℤ}
    (pn : P.n=5) (qn : Q.n=13) (rn : R.n=17) (sn : S.n=41)
    (sep : ∀ i j : Fin 6, i≠j → (![P,Q,R,S,T,U] i).n ≠ (![P,Q,R,S,T,U] j).n)
    (h : Aligned P Q R S T U a b) : False := by
  have tp : T.n≠P.n := sep 4 0 (by decide)
  have tq : T.n≠Q.n := sep 4 1 (by decide)
  have tr : T.n≠R.n := sep 4 2 (by decide)
  have ts : T.n≠S.n := sep 4 3 (by decide)
  have tu : T.n≠U.n := sep 4 5 (by decide)
  have up : U.n≠P.n := sep 5 0 (by decide)
  have uq : U.n≠Q.n := sep 5 1 (by decide)
  have ur : U.n≠R.n := sep 5 2 (by decide)
  have us : U.n≠S.n := sep 5 3 (by decide)
  have mt := mod_eight_at_t tp tq tr ts tu h
  have mu := mod_eight_at_u up uq ur us tu.symm h
  have tsmall := small_edge T.prime mt (by rwa [← rn]) (by rwa [← sn])
  have usmall := small_edge U.prime mu (by rwa [← rn]) (by rwa [← sn])
  have tl : 73≤T.n := by by_contra! e; have := tsmall (by omega); omega
  have ul : 73≤U.n := by by_contra! e; have := usmall (by omega); omega
  have mx : 89≤T.n ∨ 89≤U.n := by
    by_contra! z
    exact tu ((tsmall z.1).trans (usmall z.2).symm)
  have low : 73*89≤T.n*U.n := by
    rcases mx with ht|hu
    · simpa only [Nat.mul_comm] using Nat.mul_le_mul ht ul
    · exact Nat.mul_le_mul tl hu
  let G₀ := rightBlock P.z Q.z R.z S.z
  let C := (G₀^2).re
  have N : normZ G₀=(5:ℤ)*13*17^2*41^2 := by
    simp [G₀,rightBlock,normZ_mul,normZ_pow,P.norm,Q.norm,R.norm,S.norm,pn,qn,rn,sn]
  have N' : G₀.re^2+G₀.im^2=(5:ℤ)*13*17^2*41^2 := N
  have E : C=G₀.re^2-G₀.im^2 := by
    simp [C,pow_two,Zsqrtd.re_mul] <;> ring
  have nc : C≠0 := by
    intro z
    have ev : Even (normZ G₀) := ⟨G₀.re^2,by rw [N,← N']; omega⟩
    rw [N] at ev
    exact (by decide : ¬ Even ((5:ℤ)*13*17^2*41^2)) ev
  have Tdvd : T.n^2 ∣ C.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (right_at_t tp tq tu h))
  have Udvd : U.n^2 ∣ C.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (right_at_u up uq tu.symm h))
  have co : T.n.Coprime U.n := (Nat.coprime_primes T.prime U.prime).mpr tu
  have top := Nat.le_of_dvd (Int.natAbs_pos.mpr nc)
    (((co.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd Tdvd Udvd)
  have lim : C.natAbs ≤ 5*13*17^2*41^2 := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    push_cast
    rw [abs_le,E]
    constructor <;> nlinarith only [N',sq_nonneg G₀.re,sq_nonneg G₀.im]
  have L := Nat.pow_le_pow_left low 2
  rw [mul_pow,mul_pow] at L
  have impossible := L.trans (top.trans lim)
  norm_num at impossible

def rowTypes : Fin 6 → Fin 4 → ℤ :=
  ![![0,1,-1,-1],![1,0,-1,1],![1,1,0,1],![1,1,0,-1],![1,-1,1,0],![1,-1,-1,0]]

theorem distinct_row_types : ∀ i j : Fin 6, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

theorem full_rank_minor :
    (!![0,1,-1,-1;1,0,-1,1;1,1,0,1;1,1,0,-1]:Matrix (Fin 4) (Fin 4) ℤ).det= 4 := by
  decide +kernel

def crtWords : Fin 4 → G :=
  raw ⟨7950829,126650⟩ ⟨10230641,-6645944⟩ ⟨4,1⟩ ⟨5,4⟩ ⟨8,3⟩ ⟨8,5⟩

def crtErrors : ℤ × ℤ :=
  let v := fun j => offset (crtWords j)
  (v 2-v 0-v 1,v 3-v 0+v 1)

theorem crt_control :
    (17*41*73*89:ℤ)^2 ∣ crtErrors.1 ∧ (17*41*73*89:ℤ)^2 ∣ crtErrors.2 ∧
    crtErrors.1≠0 ∧ crtErrors.2≠0 := by
  decide +kernel

def controlWords : Fin 4 → G :=
  raw ⟨3,2⟩ ⟨5,12⟩ ⟨3,-2⟩ ⟨3,-2⟩ ⟨3,2⟩ ⟨3,-2⟩

def controlB := offset (controlWords 1)
def controlGrid : Fin 3 → Fin 3 → ℤ := grid (13^14) 0 controlB
def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![62748517,82055753,33787663],![33787663,62748517,82055753],![82055753,33787663,62748517]]

theorem control_aligned : ∀ j, offset (controlWords j)=directions 0 controlB j := by
  decide +kernel

theorem control_grid :
    (∀ i j, 0 < controlRoots i j ∧ (controlRoots i j)^2 = controlGrid i j) ∧
    Lines controlGrid (3*13^14) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

#print axioms edge_equations
#print axioms mod_eight_at_r
#print axioms mod_eight_at_s
#print axioms mod_eight_at_t
#print axioms mod_eight_at_u
#print axioms localized_fibre
#print axioms left_at_r
#print axioms left_at_s
#print axioms right_at_t
#print axioms right_at_u
#print axioms inversion
#print axioms distinct_row_types
#print axioms full_rank_minor
#print axioms crt_control
#print axioms control_aligned
#print axioms control_grid

end MagicSquareCenter.Witness.SixPrimeDoubledEdges
