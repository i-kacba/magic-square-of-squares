import MagicSquareResearch.EdgeFullPhysicalProfile

/-! Archimedean consequences of the two coupled quartics on the same lift. -/
namespace MagicSquareCenter.EdgePole
open MagicSquares.Witness.EdgeSieve

private theorem half_equations {R S U : ℚ} (q : CoupledQuartics R S U) (odd : Odd R.den) :
    let X := fullPhysicalBlock R S U
    77*(X 1)^4+3*(X 0)^4=80*(X 2)^4 ∧ 17*(X 1)^4+63*(X 0)^4=80*(X 3)^4 := by
  obtain ⟨bs,cu,_⟩ := coupled_integer_blocks q odd
  obtain ⟨s,u⟩ := coupled_integral_equations q
  have nat_eq {a b : ℕ} {x y : ℤ} {D : ℕ} (even : 2∣y.natAbs)
      (E : (a:ℤ)*x^4+(b:ℤ)*(D:ℤ)^4=5*y^4) :
      a*x.natAbs^4+b*D^4=80*(y.natAbs/2)^4 := by
    have H := congrArg Int.natAbs E
    rw [Int.natAbs_add_of_nonneg (by positivity) (by positivity)] at H
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at H
    have K := Nat.mul_div_cancel' even
    calc
      _ = 5*y.natAbs^4 := H
      _ = 5*(2*(y.natAbs/2))^4 := congrArg (fun z : ℕ => 5*z^4) K.symm
      _ = _ := by ring
  exact ⟨nat_eq (a:=77) (b:=3) bs s,nat_eq (a:=17) (b:=63) cu u⟩

private theorem height_arithmetic {D A B C : ℕ}
    (b : 77*A^4+3*D^4=80*B^4) (c : 17*A^4+63*D^4=80*C^4)
    (dl : 1409 ≤ D) (al : 3049 ≤ A) (bl : 19441 ≤ B) :
    35485472772151915 ≤ 5*(D*A*B*C) ∧
    (1985281 ≤ max (max D A) (max B C) → 10^22 ≤ 5*(D*A*B*C)) := by
  let m := max D A
  have top (a d x y z : ℕ) (coef : x+y=80)
      (E : x*a^4+y*d^4=80*z^4) : z ≤ max d a := by
    have P := Nat.pow_le_pow_left (le_max_right d a) 4
    have Q := Nat.pow_le_pow_left (le_max_left d a) 4
    have sum := Nat.add_le_add (Nat.mul_le_mul_left x P) (Nat.mul_le_mul_left y Q)
    rw [←Nat.add_mul,coef, E] at sum
    by_contra! h
    have bad := Nat.pow_lt_pow_left h (by decide : 4≠0)
    omega
  have bm : B ≤ m := top A D 77 3 B rfl b
  have cm : C ≤ m := top A D 17 63 C rfl c
  have da (n : ℕ) (big : n ≤ m) : 1409*n ≤ D*A := by
    rcases le_total D A with H|H
    · have hA : n ≤ A := by simpa [m,max_eq_right H] using big
      exact Nat.mul_le_mul dl hA
    · have hD : n ≤ D := by simpa [m,max_eq_left H] using big
      simpa [Nat.mul_comm] using Nat.mul_le_mul hD (show 1409 ≤ A by omega)
  have f (m' b' c' : ℕ) (h : m' ≤ m) (hb : b' ≤ B) (hc : c' ≤ C) :
      5*(1409*m'*b'*c') ≤ 5*(D*A*B*C) :=
    Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.mul_le_mul (da _ h) hb) hc)
  have cl : 13327 ≤ C := by
    by_contra! H
    have X := Nat.pow_le_pow_left bl 4
    have Y := Nat.pow_le_pow_left (show C ≤ 13326 by omega) 4
    norm_num at X Y
    omega
  refine ⟨f 19441 19441 13327 (bl.trans bm) bl cl,?_⟩
  intro big
  have M : 1985281 ≤ m := big.trans (max_le (by rfl) (max_le bm cm))
  have M4 : 1985281^4 ≤ max (D^4) (A^4) := by
    rcases le_total D A with h|h
    · exact (Nat.pow_le_pow_left (by simpa [m,max_eq_right h] using M : 1985281 ≤ A) 4).trans (le_max_right ..)
    · exact (Nat.pow_le_pow_left (by simpa [m,max_eq_left h] using M : 1985281 ≤ D) 4).trans (le_max_left ..)
  norm_num at M4
  have hb : 850000 ≤ B := by
    by_contra! H
    have Y := Nat.pow_le_pow_left (show B ≤ 849999 by omega) 4
    norm_num at Y
    omega
  have hc : 1300000 ≤ C := by
    by_contra! H
    have Y := Nat.pow_le_pow_left (show C ≤ 1299999 by omega) 4
    norm_num at Y
    omega
  exact (by decide : 10^22 ≤ 5*(1409*1985281*850000*1300000)).trans (f _ _ _ M hb hc)

/-- The four local thresholds and the two real quartic equations apply to the same blocks. -/
theorem quartic_height_and_prime_window_of_blocks {e : ℕ} (he : 0 < e) (f : ℕ) (R S U : ℚ)
    (hd : (5*f) ∣ e) (q : CoupledQuartics R S U)
    (prod : f = fullPhysicalBlock R S U 0 * fullPhysicalBlock R S U 1 *
      fullPhysicalBlock R S U 2 * fullPhysicalBlock R S U 3)
    (big : ∀ i, 1 < fullPhysicalBlock R S U i)
    (all : ∀ i p, p.Prime → p ∣ fullPhysicalBlock R S U i →
      p ∣ e ∧ p%8=1 ∧ fullPhysicalMinimum i ≤ p) :
    35485472772151915 ≤ e ∧ (e < 10^22 → ∀ i, (fullPhysicalBlock R S U i).Prime) := by
  let X := fullPhysicalBlock R S U
  have small (i : Fin 4) : fullPhysicalMinimum i ≤ (X i).minFac :=
    (all i _ (Nat.minFac_prime (ne_of_gt (big i))) (Nat.minFac_dvd _)).2.2
  have lo (i : Fin 4) : fullPhysicalMinimum i ≤ X i :=
    (small i).trans (Nat.le_of_dvd (lt_trans Nat.zero_lt_one (big i)) (Nat.minFac_dvd _))
  have odd : Odd R.den := by
    apply Nat.odd_iff.mpr
    by_contra bad
    have div : 2∣X 0 := Nat.dvd_of_mod_eq_zero (by change R.den%2=0; omega)
    have h := (all 0 2 Nat.prime_two div).2.1
    omega
  obtain ⟨b,c⟩ := half_equations q odd
  obtain ⟨bound,gap⟩ := height_arithmetic b c (lo 0) (lo 1) (lo 2)
  change 35485472772151915 ≤ 5*(X 0*X 1*X 2*X 3) at bound
  have actual : 5*(X 0*X 1*X 2*X 3) ≤ e := prod ▸ Nat.le_of_dvd he hd
  refine ⟨bound.trans actual, ?_⟩
  intro window i
  by_contra composite
  have low : 1409 ≤ fullPhysicalMinimum i := by fin_cases i <;> decide
  have sz := (Nat.pow_le_pow_left (low.trans (small i)) 2).trans
    (Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one (big i)) composite)
  have above : 1985281 ≤ max (max (X 0) (X 1)) (max (X 2) (X 3)) := by
    change 1985281 ≤ X i at sz
    apply sz.trans
    fin_cases i
    · exact (le_max_left (X 0) (X 1)).trans (le_max_left ..)
    · exact (le_max_right (X 0) (X 1)).trans (le_max_left ..)
    · exact (le_max_left (X 2) (X 3)).trans (le_max_right ..)
    · exact (le_max_right (X 2) (X 3)).trans (le_max_right ..)
  exact (Nat.not_le_of_lt window) ((gap above).trans actual)

theorem quartic_height_and_prime_window {e : ℕ} (he : 0<e) (H : HasFullPhysicalBlocks e) :
    35485472772151915 ≤ e ∧ ∃ f R S U, let X := fullPhysicalBlock R S U
      (5*f)∣e ∧ CoupledQuartics R S U ∧ f=X 0*X 1*X 2*X 3 ∧
      Pairwise (fun i j => (X i).Coprime (X j)) ∧ (e<10^22 → ∀ i, (X i).Prime) := by
  obtain ⟨f,R,S,U,hd,q,prod,big,cop,all⟩ := H
  obtain ⟨height, prime⟩ := quartic_height_and_prime_window_of_blocks he f R S U hd q prod big all
  exact ⟨height, f,R,S,U,hd,q,prod,cop,prime⟩

theorem quartic_height_of_board {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ} {u w : ℤ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (pair : EdgePair (g 0 0-g 1 1) (g 0 2-g 1 1) u w)
    (fixed : |normalizedCorner e u|=24/25) :
    35485472772151915 ≤ e ∧ ∃ f R S U, let X := fullPhysicalBlock R S U
      (5*f)∣e ∧ CoupledQuartics R S U ∧ f=X 0*X 1*X 2*X 3 ∧
      Pairwise (fun i j => (X i).Coprime (X j)) ∧ (e<10^22 → ∀ i, (X i).Prime) := by
  have ep := (sq 1 1).1
  rw [center] at ep
  have he : 0<e := by
    by_contra! h
    have z : e=0 := by omega
    simp [z] at ep
  exact quartic_height_and_prime_window he (full_physical_blocks_of_board lines center distinct sq pair fixed)

#print axioms quartic_height_and_prime_window
#print axioms quartic_height_of_board
end MagicSquareCenter.EdgePole
