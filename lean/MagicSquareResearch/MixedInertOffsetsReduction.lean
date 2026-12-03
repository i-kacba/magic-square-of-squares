import MagicSquareResearch.SquarefreeDoublePair

/-! Reduction of the positive mixed projection identities away from the center. -/
namespace MagicSquareCenter.MixedInertOffsets

open SquarefreeDoublePair

def Admissible {p : ℕ} (a : ZMod p) : Prop :=
  (∃ x : ZMod p, x^2=1+a) ∧ (∃ y : ZMod p, y^2=1-a)

def High {p : ℕ} (a b r : ZMod p) : Prop :=
  a^2+2*r*a*(a+b)+(a+b)^2+r^2=1

def Low {p : ℕ} (a b r : ZMod p) : Prop :=
  b^2+2*(2*r^2-1)*b*(a-b)+(a-b)^2=4*r^2*(1-r^2)

private theorem num_ne_zero_of_den_zero {p : ℕ} [Fact p.Prime] {r : ℚ}
    (h : (r.den : ZMod p)=0) : (r.num : ZMod p)≠0 := by
  intro n
  have dn := (ZMod.natCast_eq_zero_iff r.den p).mp h
  have nn := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd r.num p).mp n)
  exact (show p.Prime from Fact.out).ne_one
    (Nat.dvd_one.mp (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd nn dn))

/-- The monic high projection forces a denominator prime to the modulus
when the center is a unit. The low projection reduces at the same point. -/
theorem reduce_pair {p e : ℕ} [Fact p.Prime] (he : 0<e) (unit : (e:ZMod p)≠0)
    {a b : ℤ} (test : PositiveMixedTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2)) :
    ∃ r : ZMod p, High ((a:ZMod p)/(e:ZMod p)^2) ((b:ZMod p)/(e:ZMod p)^2) r ∧
      Low ((a:ZMod p)/(e:ZMod p)^2) ((b:ZMod p)/(e:ZMod p)^2) r := by
  obtain ⟨P,S,_⟩ := test
  let r := P.r
  let n : ℤ := r.num
  let d : ℤ := r.den
  let E : ℤ := (e:ℤ)^2
  have RN : (n:ℚ)/(d:ℚ)=r := by simpa [n,d] using r.num_div_den
  have dn : (d:ℚ)≠0 := by dsimp [d]; exact_mod_cast r.den_ne_zero
  have en : (E:ℚ)≠0 := by dsimp [E]; exact_mod_cast (pow_ne_zero 2 he.ne')
  have high : ((a:ℚ)/(E:ℚ))^2+2*r*((a:ℚ)/(E:ℚ))*(((a+b:ℤ):ℚ)/(E:ℚ))+
      (((a+b:ℤ):ℚ)/(E:ℚ))^2+r^2=1 := by
    have H := P.high
    change ((a:ℚ)/(e:ℚ)^2)^2+2*r*((a:ℚ)/(e:ℚ)^2)*
      ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)+
      ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)^2=P.t^2 at H
    have C : r^2+P.t^2=1 := P.circle
    simp only [←add_div] at H
    push_cast
    simpa only [E,Int.cast_pow,Int.cast_natCast] using
      (show ((a:ℚ)/(e:ℚ)^2)^2+2*r*((a:ℚ)/(e:ℚ)^2)*(((a:ℚ)+(b:ℚ))/(e:ℚ)^2)+
        (((a:ℚ)+(b:ℚ))/(e:ℚ)^2)^2+r^2=1 by linear_combination H+C)
  have HI : (a^2+(a+b)^2)*d^2+2*n*a*(a+b)*d+n^2*E^2=d^2*E^2 := by
    rw [←RN] at high
    field_simp [en,dn] at high
    exact_mod_cast (show ((a:ℚ)^2+(((a+b:ℤ):ℚ))^2)*(d:ℚ)^2+
      2*(n:ℚ)*(a:ℚ)*(((a+b:ℤ):ℚ))*(d:ℚ)+(n:ℚ)^2*(E:ℚ)^2=(d:ℚ)^2*(E:ℚ)^2 by
      linear_combination high)
  have HF : ((a:ZMod p)^2+((a:ZMod p)+(b:ZMod p))^2)*(d:ZMod p)^2+
      2*(n:ZMod p)*(a:ZMod p)*((a:ZMod p)+(b:ZMod p))*(d:ZMod p)+
      (n:ZMod p)^2*(E:ZMod p)^2=(d:ZMod p)^2*(E:ZMod p)^2 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z:ZMod p)) HI
  have eF : (E:ZMod p)=(e:ZMod p)^2 := by simp [E]
  have e0 : (E:ZMod p)≠0 := eF ▸ pow_ne_zero 2 unit
  have d0 : (d:ZMod p)≠0 := by
    intro D
    have n0 : (n:ZMod p)≠0 := num_ne_zero_of_den_zero (by simpa [d] using D)
    exact (mul_ne_zero (pow_ne_zero 2 n0) (pow_ne_zero 2 e0))
      (by simpa [D] using HF)
  have low : ((b:ℚ)/(E:ℚ))^2+2*(2*r^2-1)*((b:ℚ)/(E:ℚ))*(((a-b:ℤ):ℚ)/(E:ℚ))+
      (((a-b:ℤ):ℚ)/(E:ℚ))^2=4*r^2*(1-r^2) := by
    have H := P.low
    rw [S,show P.t^2=1-P.r^2 by linarith only [P.circle]] at H
    simpa only [r,E,Int.cast_pow,Int.cast_natCast,Int.cast_sub,sub_div] using H
  have LI : ((b^2+(a-b)^2)*d^2+2*(2*n^2-d^2)*b*(a-b))*d^2=4*n^2*(d^2-n^2)*E^2 := by
    rw [←RN] at low
    field_simp [en,dn] at low
    exact_mod_cast (show (((b:ℚ)^2+(((a-b:ℤ):ℚ))^2)*(d:ℚ)^2+
      2*(2*(n:ℚ)^2-(d:ℚ)^2)*(b:ℚ)*(((a-b:ℤ):ℚ)))*(d:ℚ)^2=
      4*(n:ℚ)^2*((d:ℚ)^2-(n:ℚ)^2)*(E:ℚ)^2 by linear_combination low)
  have LF : (((b:ZMod p)^2+((a:ZMod p)-(b:ZMod p))^2)*(d:ZMod p)^2+
      2*(2*(n:ZMod p)^2-(d:ZMod p)^2)*(b:ZMod p)*((a:ZMod p)-(b:ZMod p)))*(d:ZMod p)^2=
      4*(n:ZMod p)^2*((d:ZMod p)^2-(n:ZMod p)^2)*(E:ZMod p)^2 := by
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z:ZMod p)) LI
  refine ⟨(n:ZMod p)/(d:ZMod p),?_⟩
  rw [←eF]
  constructor
  · unfold High
    simp only [←add_div]
    field_simp [d0,e0]
    linear_combination HF
  · unfold Low
    simp only [←sub_div]
    field_simp [d0,e0]
    linear_combination LF

private theorem admissible_neg {p : ℕ} {a : ZMod p} (h : Admissible a) : Admissible (-a) :=
  by simpa only [Admissible, sub_eq_add_neg, neg_neg] using h.symm

def Board {p : ℕ} (a b : ZMod p) : Prop :=
  Admissible a ∧ Admissible b ∧ Admissible (a+b) ∧ Admissible (a-b)

theorem board_swap {p : ℕ} {a b : ZMod p} (B : Board a b) : Board b a :=
  ⟨B.2.1,B.1,by simpa only [add_comm b a] using B.2.2.1,
    by simpa only [neg_sub] using admissible_neg B.2.2.2⟩

theorem board_neg_right {p : ℕ} {a b : ZMod p} (B : Board a b) : Board a (-b) :=
  ⟨B.1,admissible_neg B.2.1,by simpa only [sub_eq_add_neg] using B.2.2.2,by simpa only [sub_neg_eq_add] using B.2.2.1⟩

theorem board_of_grid {p e : ℕ} [Fact p.Prime] (unit : (e:ZMod p)≠0) {a b : ℤ}
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    Board ((a:ZMod p)/(e:ZMod p)^2) ((b:ZMod p)/(e:ZMod p)^2) := by
  have S (x : ℤ) (h : PositiveSquare x) : ∃ q : ZMod p, q^2=(x:ZMod p)/(e:ZMod p)^2 := by
    obtain ⟨_,u,hu⟩ := h
    refine ⟨(u:ZMod p)/(e:ZMod p),?_⟩
    rw [hu,div_pow,Int.cast_pow,Int.cast_natCast]
  have A (x : ℤ) (hp : PositiveSquare ((e:ℤ)^2+x)) (hm : PositiveSquare ((e:ℤ)^2-x)) :
      Admissible ((x:ZMod p)/(e:ZMod p)^2) := by
    constructor
    · simpa only [Int.cast_add,Int.cast_pow,Int.cast_natCast,add_div,div_self (pow_ne_zero 2 unit)]
        using S _ hp
    · simpa only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,sub_div,div_self (pow_ne_zero 2 unit)]
        using S _ hm
  refine ⟨A a (sq 0 0) (sq 2 2),A b (sq 0 2) (sq 2 0),?_,?_⟩
  · rw [←add_div,←Int.cast_add]
    exact A (a+b) (by simpa [grid,add_assoc] using sq 2 1)
      (by simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 0 1)
  · rw [←sub_div,←Int.cast_sub]
    exact A (a-b) (by simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 1 2)
      (by simpa [grid,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using sq 1 0)

#print axioms reduce_pair
#print axioms board_of_grid
end MagicSquareCenter.MixedInertOffsets
