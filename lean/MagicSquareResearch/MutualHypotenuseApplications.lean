import MagicSquareResearch.MutualHypotenuse
import MagicSquareResearch.GridCollisions
import MagicSquareResearch.NoncongruentAxisFermat
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Applications, the Jacobi-product check, and the fixed triangle control. -/
namespace MagicSquareMutualHypotenuse
open MagicSquareCircleHeight MagicSquareCircleAxis

/-- Adding the mutual prime conditions to the exact corner criterion. -/
theorem official_iff_mutual_primes :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (e : ℕ) (T S : Triangle),
        let m := (e:ℤ)^2
        let a := T.a*S.a
        let b := T.b*S.b
        0 < e ∧ e^2=T.h*S.h ∧ a ≠ 0 ∧ b ≠ 0 ∧ |a|+|b| < m ∧ Pair m a ∧ Pair m b ∧
        (∀ p : ℕ, p.Prime → p ∣ S.h → PrimeCondition p T) ∧
        (∀ p : ℕ, p.Prime → p ∣ T.h → PrimeCondition p S) := by
  rw [MagicSquareCollisions.official_iff_four_corner_tests]
  constructor
  · rintro ⟨e,T,S,he,eq,ha,hb,small,sa,sb⟩
    exact ⟨e,T,S,he,eq,ha,hb,small,sa,sb,mutual_primes T S eq sa sb⟩
  · rintro ⟨e,T,S,he,eq,ha,hb,small,sa,sb,_⟩
    exact ⟨e,T,S,he,eq,ha,hb,small,sa,sb⟩

/-- On a nondegenerate fiber the positive square class of twice the leg product is nontrivial. -/
theorem nonsquare_class (T : Triangle) (ha : T.a ≠ 0) (hb : T.b ≠ 0) :
    ¬ IsSquare (2*|(T.a:ℚ)| * |(T.b:ℚ)|) := by
  intro h
  let A := |(T.a:ℚ)|
  let B := |(T.b:ℚ)|
  have ap : 0 < A := abs_pos.mpr (by exact_mod_cast ha)
  have bp : 0 < B := abs_pos.mpr (by exact_mod_cast hb)
  obtain ⟨r,hr⟩ := h.exists_sq
  change 2*A*B=r^2 at hr
  have r0 : r ≠ 0 := by
    intro hz
    have pos : 0 < 2*A*B := by positivity
    rw [hr,hz] at pos
    norm_num at pos
  have circ : A^2+B^2=(T.h:ℚ)^2 := by
    dsimp [A,B]
    rw [sq_abs,sq_abs]
    exact_mod_cast T.circle
  apply MagicSquareNoncongruentAxis.one_not_congruent
    (a := 2*A/r) (b := 2*B/r) (c := 2*(T.h:ℚ)/r)
  · have eq : (2*A)^2+(2*B)^2=(2*(T.h:ℚ))^2 := by linear_combination 4*circ
    rw [div_pow,div_pow,div_pow,← add_div,eq]
  · have eq : (2*A)*(2*B)=2*r^2 := by linear_combination 2*hr
    rw [div_mul_div_comm,← pow_two,eq,mul_div_cancel_right₀ _ (pow_ne_zero _ r0)]

/-- The Jacobi sign at a triangle's own hypotenuse is already fixed. -/
theorem own_jacobi (T : Triangle) : jacobiSym (2*T.a*T.b) T.h=1 := by
  unfold jacobiSym
  apply List.prod_eq_one
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_pmap.mp ha
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactorsList hp⟩
  exact own_character T ((Nat.mem_primeFactorsList T.pos.ne').mp hp).2

/-- The partner's combined Jacobi sign adds no condition when the symbol has unit numerator. -/
theorem partner_jacobi_auto (T S : Triangle) {e : ℕ} (h : e^2=T.h*S.h)
    (hu : (2*T.a*T.b).gcd (e:ℤ)=1) : jacobiSym (2*T.a*T.b) S.h=1 := by
  have he : jacobiSym (2*T.a*T.b) (T.h*S.h)=1 := by
    rw [← h,jacobiSym.pow_right,jacobiSym.sq_one hu]
  rwa [jacobiSym.mul_right' _ T.pos.ne' S.pos.ne',own_jacobi,one_mul] at he

/-- The square part in twice the leg product of (161,240,289) is 16. -/
theorem fixed289_class (T S : Triangle) {p e : ℕ} (hp : p.Prime) (hk : p ∣ S.h)
    (ha : T.a=161) (hb : T.b=240) (h : e^2=T.h*S.h)
    (sa : Pair ((e:ℤ)^2) (T.a*S.a)) (sb : Pair ((e:ℤ)^2) (T.b*S.b)) :
    IsSquare (4830:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have sq := (partner_prime T S hp hk h sa.1 sb.1).1
  have eq : 2*((161:ℤ):ZMod p)*((240:ℤ):ZMod p)=(4:ZMod p)^2*4830 := by norm_num
  rw [ha,hb,eq] at sq
  have h4 : (4:ZMod p) ≠ 0 := by
    intro hn
    have hd := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using hn)
    have h2 := hp.dvd_of_dvd_pow (show p ∣ (2:ℕ)^2 from hd)
    exact (hypotenuse_prime_ne_two S hk) ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
  simpa [pow_ne_zero 2 h4] using sq.div (IsSquare.sq (4:ZMod p))

theorem fixed289_prime_obstructions (T S : Triangle) {e : ℕ} (ha : T.a=161) (hb : T.b=240)
    (h : e^2=T.h*S.h) (sa : Pair ((e:ℤ)^2) (T.a*S.a)) (sb : Pair ((e:ℤ)^2) (T.b*S.b)) :
    (¬5 ∣ S.h) ∧ (¬37 ∣ S.h) ∧ (¬97 ∣ S.h) := by
  refine ⟨?_,?_,?_⟩
  · intro h5
    have f := (partner_prime T S (by decide : Nat.Prime 5) h5 h sa.1 sb.1).2.2
    rw [hb] at f
    exact (by decide : ¬(5:ℤ)^2 ∣ 240) (f (by decide))
  · intro h37
    exact (by unfold IsSquare; decide +kernel : ¬IsSquare (4830:ZMod 37))
      (fixed289_class T S (by decide) h37 ha hb h sa sb)
  · intro h97
    exact (by unfold IsSquare; decide +kernel : ¬IsSquare (4830:ZMod 97))
      (fixed289_class T S (by decide) h97 ha hb h sa sb)

theorem fixed289_oriented_obstruction (T S : Triangle) {e : ℕ} (ha : T.a=161)
    (ev : (2:ℤ) ∣ S.a) (h : e^2=T.h*S.h)
    (sa : Pair ((e:ℤ)^2) (T.a*S.a)) (sb : Pair ((e:ℤ)^2) (T.b*S.b)) :
    IsSquare (4830:ZMod 41) ∧ ¬41 ∣ S.h := by
  refine ⟨by unfold IsSquare; decide +kernel,?_⟩
  intro hp
  have u := (oriented_prime T S (by decide : Nat.Prime 41) hp ev h sa.1 sb.1).1
  rw [ha] at u
  exact (by unfold IsSquare; decide +kernel : ¬IsSquare ((161:ℤ):ZMod 41)) u

/-- A primitive square-hypotenuse triangle matches the boundary data at the
earlier congruence moduli, while 37 divides its hypotenuse root. -/
theorem fixed289_congruence_control :
    let Q : ℤ := 2*289*7*23*31*47*79*97
    let m : ℤ := 4155966929912
    let n := m^2+1
    let c := 4*m*(m^2-1)
    let d := m^4-6*m^2+1
    c^2+d^2=n^4 ∧ c.gcd d=1 ∧ 8 ∣ c ∧
    0 < 2*161*c ∧ 2*161*c < 240*d ∧ 161*c+240*d < 289*n^2 ∧
    n%Q=1 ∧ c%Q=0 ∧ d%Q=1 ∧ 37 ∣ n := by
  decide +kernel

#print axioms official_iff_mutual_primes
#print axioms nonsquare_class
#print axioms own_jacobi
#print axioms partner_jacobi_auto
#print axioms fixed289_class
#print axioms fixed289_prime_obstructions
#print axioms fixed289_oriented_obstruction
#print axioms fixed289_congruence_control

end MagicSquareMutualHypotenuse
