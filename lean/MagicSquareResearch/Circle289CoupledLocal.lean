import MagicSquareResearch.CircleLocal
import MagicSquareResearch.CircleAxis

/-! Joint residue restrictions for the fixed first triangle (161,240,289). -/
namespace MagicSquareCircle289Coupled
open MagicSquareCircleHeight MagicSquareCircleAxis

private theorem cast_square {p : ℕ} {x : ℤ} (h : IsSquare x) : IsSquare (x:ZMod p) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,by simp [hr]⟩

private theorem circle_mod (p : ℕ) (S : Triangle) :
    (S.a:ZMod p)^2+(S.b:ZMod p)^2=(S.h:ZMod p)^2 := by
  have h := congrArg (fun x : ℤ => (x:ZMod p)) S.circle
  push_cast at h
  exact h

private theorem hyp_square_mod (p : ℕ) (S : Triangle) {n : ℕ} (h : S.h=n^2) :
    IsSquare (S.h:ZMod p) := by
  rw [h,Nat.cast_pow]
  exact IsSquare.sq (n:ZMod p)

private theorem fourth17 :
    ∀ c d : ZMod 17, c^2+d^2=1 → IsSquare c → IsSquare d → c=0 ∨ d=0 := by
  unfold IsSquare
  decide +kernel

private theorem leg_square17 {h a c : ℤ} (hs : IsSquare (289*h+a*c))
    (ha : IsSquare (a:ZMod 17)) (ha0 : (a:ZMod 17) ≠ 0) : IsSquare (c:ZMod 17) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have q := cast_square (p := 17) hs
  push_cast at q
  have sq : IsSquare ((a:ZMod 17)*(c:ZMod 17)) :=
    by simpa only [show (289:ZMod 17)=0 by decide,zero_mul,zero_add] using q
  simpa [ha0] using sq.div ha

theorem leg_square_residues17 (S : Triangle)
    (sa : Pair ((289:ℤ)*S.h) (161*S.a)) (sb : Pair ((289:ℤ)*S.h) (240*S.b)) :
    IsSquare (S.a:ZMod 17) ∧ IsSquare (S.b:ZMod 17) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ⟨leg_square17 sa.1 (by unfold IsSquare; decide +kernel) (by decide),
    leg_square17 sb.1 (by unfold IsSquare; decide +kernel) (by decide)⟩

private theorem upgrade17 {h a c : ℤ} (ha : IsCoprime 289 a)
    (hs : IsSquare (289*h+a*c)) (hc : (17:ℤ) ∣ c) : (289:ℤ) ∣ c := by
  obtain ⟨r,hr⟩ := hs.exists_sq
  have h17 : (17:ℤ) ∣ (289:ℤ) := by decide
  have hd : (17:ℤ) ∣ r^2 := by
    rw [← hr]
    exact dvd_add (dvd_mul_of_dvd_left h17 h) (dvd_mul_of_dvd_right hc a)
  have prime : Prime (17:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have hr' := prime.dvd_of_dvd_pow hd
  have hd' : (289:ℤ) ∣ 289*h+a*c := by
    rw [hr]
    exact pow_dvd_pow_of_dvd hr' 2
  exact ha.dvd_of_dvd_mul_left ((dvd_add_right (dvd_mul_right (289:ℤ) h)).mp hd')

/-- Away from the prime 17 in the second hypotenuse, one leg is divisible
by 17 squared. Both corner tests enter the reduction. -/
theorem leg_divisibility17 (S : Triangle) {n : ℕ} (h : S.h=n^2) (hn : ¬17 ∣ n)
    (sa : Pair ((289:ℤ)*S.h) (161*S.a)) (sb : Pair ((289:ℤ)*S.h) (240*S.b)) :
    (289:ℤ) ∣ S.a ∨ (289:ℤ) ∣ S.b := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hn0 : (n:ZMod 17) ≠ 0 := fun e => hn ((ZMod.natCast_eq_zero_iff ..).mp e)
  have h0 : (S.h:ZMod 17) ≠ 0 := by rw [h,Nat.cast_pow]; exact pow_ne_zero _ hn0
  let c := (S.a:ZMod 17)/S.h
  let d := (S.b:ZMod 17)/S.h
  have circ : c^2+d^2=1 := by
    dsimp only [c,d]
    rw [div_pow,div_pow,← add_div,circle_mod 17 S,div_self (pow_ne_zero _ h0)]
  have ⟨sca,scb⟩ := leg_square_residues17 S sa sb
  have sh := hyp_square_mod 17 S h
  rcases fourth17 c d circ (sca.div sh) (scb.div sh) with hc | hd
  · have hc' : (17:ℤ) ∣ S.a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((div_eq_zero_iff.mp hc).resolve_right h0)
    exact Or.inl (upgrade17 (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) sa.1 hc')
  · have hd' : (17:ℤ) ∣ S.b :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((div_eq_zero_iff.mp hd).resolve_right h0)
    exact Or.inr (upgrade17 (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) sb.1 hd')

private theorem joint79 :
    ∀ c d : ZMod 79, c^2+d^2=1 →
      Pair 289 (161*c) → Pair 289 (240*d) → c=0 ∨ d=0 := by
  unfold Pair IsSquare
  decide +kernel

private theorem axis_divisibility (p : ℕ) [Fact p.Prime] (S : Triangle) {n : ℕ} (h : S.h=n^2)
    (h0 : (S.h:ZMod p) ≠ 0)
    (table : ∀ c d : ZMod p, c^2+d^2=1 →
      Pair 289 (161*c) → Pair 289 (240*d) → c=0 ∨ d=0)
    (sa : Pair ((289:ℤ)*S.h) (161*S.a)) (sb : Pair ((289:ℤ)*S.h) (240*S.b)) :
    (p:ℤ) ∣ S.a*S.b := by
  have sh := hyp_square_mod p S h
  let c := (S.a:ZMod p)/S.h
  let d := (S.b:ZMod p)/S.h
  have circ : c^2+d^2=1 := by
    dsimp only [c,d]
    rw [div_pow,div_pow,← add_div,circle_mod p S,div_self (pow_ne_zero _ h0)]
  have pair (a x : ℤ) (tests : Pair ((289:ℤ)*S.h) (a*x)) :
      Pair (289:ZMod p) ((a:ZMod p)*((x:ZMod p)/S.h)) := by
    have sp := (cast_square tests.1).div sh
    have sm := (cast_square tests.2).div sh
    push_cast at sp sm
    exact ⟨by simpa [add_div,mul_div_assoc,h0] using sp,
      by simpa [sub_div,mul_div_assoc,h0] using sm⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  have pa : Pair (289:ZMod p) (161*c) := by simpa only [c,Int.cast_ofNat] using pair 161 S.a sa
  have pb : Pair (289:ZMod p) (240*d) := by simpa only [d,Int.cast_ofNat] using pair 240 S.b sb
  rcases table c d circ pa pb with hc | hd
  · rw [(div_eq_zero_iff.mp hc).resolve_right h0,zero_mul]
  · rw [(div_eq_zero_iff.mp hd).resolve_right h0,mul_zero]

/-- At the inert prime 79 at least one of the corresponding legs vanishes. -/
theorem leg_divisibility79 (S : Triangle) {n : ℕ} (h : S.h=n^2)
    (sa : Pair ((289:ℤ)*S.h) (161*S.a)) (sb : Pair ((289:ℤ)*S.h) (240*S.b)) :
    (79:ℤ) ∣ S.a*S.b := by
  let _ : Fact (Nat.Prime 79) := ⟨by decide⟩
  have hn : ¬IsSquare (-1:ZMod 79) := by unfold IsSquare; decide +kernel
  exact axis_divisibility 79 S h (MagicSquareCircleLocal.hyp_unit S hn) joint79 sa sb

private theorem unit97 (S : Triangle)
    (sa : Pair ((289:ℤ)*S.h) (161*S.a)) (sb : Pair ((289:ℤ)*S.h) (240*S.b)) :
    (S.h:ZMod 97) ≠ 0 := by
  let _ : Fact (Nat.Prime 97) := ⟨by decide⟩
  intro hz
  let c := (S.a:ZMod 97)
  let d := (S.b:ZMod 97)
  have circ : c^2+d^2=0 := by simpa [c,d,hz] using circle_mod 97 S
  have hd : d ≠ 0 := by
    intro h
    have hc : c^2=0 := by simpa [h] using circ
    have hc0 := (pow_eq_zero_iff two_ne_zero).mp hc
    exact S.primitive 97 Fact.out ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h⟩
  have product (a l : ℤ) (h : IsSquare (289*S.h+a*l)) :
      IsSquare ((a:ZMod 97)*(l:ZMod 97)) := by
    have sq := cast_square (p := 97) h
    push_cast at sq
    simpa [hz] using sq
  have coeff : IsSquare (161:ZMod 97) := ⟨8,by decide⟩
  have ca : IsSquare c := by
    simpa [c,show (161:ZMod 97)≠0 by decide] using ((product _ _ sa.1).div coeff)
  have cs : c^2=((22:ZMod 97)*d)^2 := by
    rw [mul_pow,show (22:ZMod 97)^2 = -1 by decide,neg_one_mul]
    linear_combination circ
  have sd : IsSquare d := by
    rcases eq_or_eq_neg_of_sq_eq_sq c (22*d) cs with h | h
    · rw [h] at ca
      simpa [show (22:ZMod 97)≠0 by decide] using ca.div (show IsSquare (22:ZMod 97) from ⟨33,by decide⟩)
    · rw [h,← neg_mul] at ca
      have q := ca.div (show IsSquare (-22:ZMod 97) from ⟨(22:ZMod 97)*33,by decide⟩)
      rwa [mul_div_cancel_left₀ d (by decide : (-22:ZMod 97) ≠ 0)] at q
  have bad : ¬IsSquare (240:ZMod 97) := by unfold IsSquare; decide +kernel
  exact bad (by simpa [d,hd] using (product _ _ sb.1).div sd)

private theorem joint97 :
    ∀ c d : ZMod 97, c^2+d^2=1 →
      Pair 289 (161*c) → Pair 289 (240*d) → c=0 ∨ d=0 := by
  unfold Pair IsSquare
  decide +kernel

/-- At the split prime 97 the two tests rule out a zero hypotenuse residue.
On the unit chart they force at least one leg to vanish. -/
theorem leg_divisibility97 (S : Triangle) {n : ℕ} (h : S.h=n^2)
    (sa : Pair ((289:ℤ)*S.h) (161*S.a)) (sb : Pair ((289:ℤ)*S.h) (240*S.b)) :
    ¬97 ∣ n ∧ (97:ℤ) ∣ S.a*S.b := by
  let _ : Fact (Nat.Prime 97) := ⟨by decide⟩
  have h0 := unit97 S sa sb
  refine ⟨?_,axis_divisibility 97 S h h0 joint97 sa sb⟩
  intro hd
  apply h0
  rw [h,Nat.cast_pow,(ZMod.natCast_eq_zero_iff n 97).mpr hd]
  norm_num

private def preliminary {p : ℕ} (c d : ZMod p) : Prop :=
  c^2+d^2=1 ∧ c*d ≠ 0 ∧ IsSquare (289^2-(161*c)^2) ∧ IsSquare (289^2-(240*d)^2)

/-- These two nonaxis residues pass the preliminary products and, respectively,
exactly the first or the second remaining test. -/
theorem individually_possible17 :
    preliminary (4:ZMod 17) 6 ∧ Pair (289:ZMod 17) (161*4) ∧ ¬Pair (289:ZMod 17) (240*6) ∧
    preliminary (6:ZMod 17) 4 ∧ ¬Pair (289:ZMod 17) (161*6) ∧ Pair (289:ZMod 17) (240*4) := by
  unfold preliminary Pair IsSquare
  decide +kernel

/-- The two tests also eliminate distinct nonaxis preliminary residues at 97. -/
theorem individually_possible97 :
    preliminary (3:ZMod 97) 34 ∧ Pair (289:ZMod 97) (161*3) ∧ ¬Pair (289:ZMod 97) (240*34) ∧
    preliminary (10:ZMod 97) 17 ∧ ¬Pair (289:ZMod 97) (161*10) ∧ Pair (289:ZMod 97) (240*17) := by
  unfold preliminary Pair IsSquare
  decide +kernel

#print axioms leg_square_residues17
#print axioms leg_divisibility17
#print axioms leg_divisibility79
#print axioms leg_divisibility97
#print axioms individually_possible17
#print axioms individually_possible97

end MagicSquareCircle289Coupled
