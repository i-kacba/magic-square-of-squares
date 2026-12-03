import MagicSquareResearch.ThreePrimeSharedEdgeBalancedLocal

/-! Dyadic restrictions on the shared edge when the simple prime is extreme
in all three retained words. -/
namespace ThreePrimeResidual.SharedEdge.Dyadic
open MagicSquareCenter
open Physical (retained)
open SharedCornerBalanced (side Fits)

private theorem odd_unit (k : ℕ) (hk : k≠0) {a : ℤ} (ha : Odd a) :
    IsUnit (a:ZMod (2^k)) := by
  have hn : ¬2∣a.natAbs := by
    intro h
    have H : (2:ℤ) ∣ a := Int.natCast_dvd.mpr h
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := even_iff_two_dvd.mpr H
    omega
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (d:=k) (Nat.pos_of_ne_zero hk) (a:=a.natAbs)).mpr hn
  cases a with
  | ofNat a => simpa using hu
  | negSucc a => simpa [add_comm] using hu.neg

private theorem cast_zero (k : ℕ) (a : ℤ) :
    (a:ZMod (2^k))=0 ↔ (2:ℤ)^k∣a := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.intCast_zmod_eq_zero_iff_dvd a (2^k)

private theorem saved_corners :
    ∀ s : Fin 4, 2 ≤ s.val → retained s 0=0 ∧ retained s 1=1 := by decide +kernel

private theorem other_edge {s : Fin 4} (hs : 2 ≤ s.val) (x y : ℤ) :
    ∃ c : ℤ, Odd c ∧ directions x y (retained s 2)=
      directions x y (retained s 0)+c*directions x y (retained s 1) := by
  fin_cases s
  · norm_num at hs
  · norm_num at hs
  · exact ⟨-1,odd_one.neg,by simp [retained,directions,sub_eq_add_neg]⟩
  · exact ⟨1,odd_one,by simp [retained,directions]⟩

private theorem abs_signed {a b : ℤ} (h : |a|=|b|) :
    ∃ e : ℤ, Odd e ∧ b=e*a := by
  rcases abs_eq_abs.mp h with h|h
  · exact ⟨1,odd_one,by simpa using h.symm⟩
  · exact ⟨-1,odd_one.neg,by rw [h]; ring⟩

/-- If all three retained blocks have odd real and zero imaginary residue,
the physical sum or difference forces the common factor to have zero
imaginary residue too. -/
theorem common_im {k : ℕ} (hk : k≠0) {s : Fin 4} (hs : 2 ≤ s.val) {x y : ℤ}
    {B : Fin 3 → G} {C : G} (hr : ∀ i, Odd (B i).re)
    (hi : ∀ i, (2:ℤ)^k∣(B i).im)
    (fit : ∀ i, |((B i)*C).im|=|directions x y (retained s i)|) :
    (2:ℤ)^k∣C.im ∧ ∀ j, (2:ℤ)^k∣directions x y j := by
  obtain ⟨c,oc,E⟩ := other_edge hs x y
  choose e oe Q using fun i => abs_signed (fit i)
  have eqn (i : Fin 3) : (directions x y (retained s i):ZMod (2^k))=
      ((e i*(B i).re:ℤ):ZMod (2^k))*(C.im:ZMod (2^k)) := by
    rw [Q i,Zsqrtd.im_mul]
    push_cast
    rw [(cast_zero _ _).mpr (hi i),zero_mul,add_zero]
    ring
  have L := congrArg (Int.castRingHom (ZMod (2^k))) E
  simp only [map_add,map_mul] at L
  simp only [Int.coe_castRingHom,eqn] at L
  let d := e 2*(B 2).re-e 0*(B 0).re-c*(e 1*(B 1).re)
  have od : Odd d := ((oe 2 |>.mul (hr 2)).sub_odd ((oe 0).mul (hr 0))).sub_odd
    (oc.mul ((oe 1).mul (hr 1)))
  have d0 : (d:ZMod (2^k))*(C.im:ZMod (2^k))=0 := by
    dsimp only [d]
    push_cast
    push_cast at L
    linear_combination L
  have C0 : (C.im:ZMod (2^k))=0 := (odd_unit k hk od).mul_right_inj.mp (by simpa using d0)
  have corn := saved_corners s hs
  have X : (2:ℤ)^k∣x := (cast_zero _ _).mp (by simpa [corn.1,directions,C0] using eqn 0)
  have Y : (2:ℤ)^k∣y := (cast_zero _ _).mp (by simpa [corn.2,directions,C0] using eqn 1)
  refine ⟨(cast_zero _ _).mp C0,fun j=>?_⟩
  fin_cases j <;> simp [directions,X,Y,dvd_add X Y,dvd_sub X Y]

theorem square_parity {z : G} (o : Odd (normZ z)) : Odd (z^2).re ∧ Even (z^2).im := by
  have R : (z^2).re=normZ z-2*z.im^2 := by simp [pow_two,normZ,Zsqrtd.re_mul]; ring
  have I : (z^2).im=2*(z.re*z.im) := by simp [pow_two,Zsqrtd.im_mul]; ring
  rw [R,I]
  exact ⟨o.sub_even (even_two.mul_right _),even_two.mul_right _⟩

theorem fourth_parity {z : G} (o : Odd (normZ z)) :
    Odd (z^4).re ∧ Even (z^4).im := by
  rw [show 4=2*2 by decide,pow_mul]
  have H : Odd (normZ (z^2)) := by rw [normZ_pow]; exact o.pow
  exact square_parity H

private theorem side_re (z : G) (b : Bool) : (side z b).re=z.re := by
  cases b <;> simp [side]

private theorem side_even {z : G} (h : Even z.im) (b : Bool) : Even (side z b).im := by
  cases b <;> simpa [side] using h

private theorem side_dvd {m : ℤ} {z : G} (b : Bool) :
    m∣(side z b).im ↔ m∣z.im := by
  cases b <;> simp [side]

private theorem square_im (z : G) : (z^2).im=2*(z.re*z.im) := by
  simp [pow_two,Zsqrtd.im_mul]
  ring

private theorem square_re_odd {z : G} (R : Odd z.re) (I : Even z.im) : Odd (z^2).re := by
  have E : (z^2).re=z.re^2-z.im^2 := by simp [pow_two,Zsqrtd.re_mul]; ring
  rw [E]
  exact R.pow.sub_even (I.pow_of_ne_zero (by decide))

private theorem product_re_odd {X Y : G} (XR : Odd X.re) (YR : Odd Y.re)
    (XI : Even X.im) (YI : Even Y.im) : Odd (X*Y).re := by
  rw [Zsqrtd.re_mul]
  simpa only [neg_one_mul,neg_mul,sub_eq_add_neg,one_mul] using (XR.mul YR).sub_even (YI.mul_left X.im)

private theorem double_div {k : ℕ} {X : G} (H : (2:ℤ)^k∣X.im) :
    (2:ℤ)^(k+1)∣(X^2).im := by
  obtain ⟨a,A⟩ := H
  use X.re*a
  rw [square_im,A,pow_succ]
  ring

private theorem pair_div {m : ℤ} {X Y : G} (x : m∣X.im) (y : m∣Y.im) :
    m∣(X*Y).im := by
  rw [Zsqrtd.im_mul]
  exact dvd_add (dvd_mul_of_dvd_right y _) (dvd_mul_of_dvd_left x _)

private theorem product_div_iff {k : ℕ} (hk : k≠0) {X Y : G} (o : Odd Y.re)
    (h : (2:ℤ)^k∣Y.im) :
    (2:ℤ)^k∣(X*Y).im ↔ (2:ℤ)^k∣X.im := by
  constructor
  · intro j
    have e := (cast_zero _ _).mpr j
    rw [Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,(cast_zero _ _).mpr h,mul_zero,zero_add] at e
    exact (cast_zero _ _).mp ((odd_unit k hk o).mul_left_inj.mp (by simpa using e))
  · exact fun a => pair_div a h

/-- Matching the dyadic divisibility of the two depth-two fourth powers is
forced at every level. The input factor at the shared edge may be the
conjugate of the common simple-prime power, that power, or rational. -/
theorem matched_divisibility {k : ℕ} {s : Fin 4} (hs : 2 ≤ s.val) {x y : ℤ}
    {X Y C S : G} (XR : Odd X.re) (YR : Odd Y.re) (XI : Even X.im) (YI : Even Y.im)
    (A : (2:ℤ)^k∣X.im) (B : (2:ℤ)^k∣Y.im)
    (SR : Odd S.re) (si : (2:ℤ)^(k+1)∣C.im → (2:ℤ)^(k+1)∣S.im)
    {a b : Fin 3 → Bool} {as bs : Bool}
    (fit : ∀ i, |(((side X (a i))^2*(side Y (b i))^2)*C).im|=
      |directions x y (retained s i)|)
    (shared : |((side X as*side Y bs)*S).im|=|directions x y s|) :
    (2:ℤ)^(k+1)∣C.im ∧
      ((2:ℤ)^(k+1)∣X.im ↔ (2:ℤ)^(k+1)∣Y.im) := by
  have xR (d : Bool) : Odd (side X d).re := by rwa [side_re]
  have yR (d : Bool) : Odd (side Y d).re := by rwa [side_re]
  obtain ⟨D,E⟩ := common_im (k:=k+1) (by omega) hs
    (fun i => product_re_odd (square_re_odd (xR _) (side_even XI _))
      (square_re_odd (yR _) (side_even YI _))
      (by rw [square_im]; exact even_two.mul_right _)
      (by rw [square_im]; exact even_two.mul_right _))
    (fun i => pair_div (double_div ((side_dvd _).mpr A)) (double_div ((side_dvd _).mpr B))) fit
  have sh : (2:ℤ)^(k+1)∣((side X as*side Y bs)*S).im := by
    rcases abs_eq_abs.mp shared with h|h <;> rw [h]
    · exact E s
    · exact dvd_neg.mpr (E s)
  have inner := (product_div_iff (by omega : k+1≠0) SR (si D)).mp sh
  refine ⟨D,?_⟩
  constructor
  · intro H
    rw [mul_comm] at inner
    exact (side_dvd bs).mp ((product_div_iff (by omega : k+1≠0) (xR as)
      ((side_dvd as).mpr H)).mp inner)
  · intro H
    exact (side_dvd as).mp ((product_div_iff (by omega : k+1≠0) (yR bs)
      ((side_dvd bs).mpr H)).mp inner)

#print axioms common_im
#print axioms matched_divisibility
end ThreePrimeResidual.SharedEdge.Dyadic

