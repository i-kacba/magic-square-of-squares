import MagicSquareResearch.EdgeOtherJacobians
import MagicSquareResearch.EdgeOtherJacobiansCantor

/-! The exact 24/25 cover maps into the two collision disks of the 01 quotient. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians

open EdgeGenusTwo

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

private def powerTest (k : ℕ) (x : ZMod 43) : Bool :=
  (List.range 43).any (fun n => (n : ZMod 43)^k == x)

private theorem fourth_test : ∀ a : ZMod 43, powerTest 4 (a^4) = true := by
  decide +kernel

private theorem square_test : ∀ a : ZMod 43, powerTest 2 (a^2) = true := by
  decide +kernel

private theorem square_test_of_square {a : ZMod 43} (h : IsSquare a) : powerTest 2 a = true := by
  obtain ⟨r,rfl⟩ := (isSquare_iff_exists_sq _).mp h
  exact square_test r

private theorem exact_factor_test43 :
    ∀ r : ZMod 43,
      powerTest 4 ((77*r^4+3)/(5 : ZMod 43)) = true → powerTest 4 ((17*r^4+63)/(5 : ZMod 43)) = true →
      powerTest 2 (238*(1309*r^4+2499)) = true → powerTest 2 (22*(1309*r^4+99)) = true →
      r^4 = 1 := by
  decide +kernel

private theorem good43 : goodPrime (models 0) 43 := by
  unfold goodPrime
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem normalized_ratio_mod43 :
    ∀ r s : ZMod 43, r^4 = 1 →
      77*r^4+3=5*s^4 → (2*r)^2 = s^2 ∧ s ≠ 0 := by
  decide +kernel

/-- Rational-point uniqueness in the two disks above X=1 at 43.
The denominator condition imposes good reduction of the displayed abscissa. -/
def DiskUniqueness01 : Prop :=
  ∀ n d : ℤ, ∀ Y : ℚ, (d : ZMod 43) ≠ 0 →
    (n : ZMod 43)^2 = (d : ZMod 43)^2 →
    Y^2 = quintic (models 0) (((n : ℚ)/(d : ℚ))^2) →
    ((n : ℚ)/(d : ℚ))^2 = 1

theorem edge_collision_of_disk01 (b : DiskUniqueness01)
    {v : ℚ} (hl : -25 < v) (hu : v < 25) (hs : SmoothEdge.SixSquares v) : v^2 = 576 := by
  obtain ⟨R,S,U,t,y,h,ht,e1,e2,hc⟩ := edge_coupled_quartics hl hu hs
  have hq : CoupledQuartics R S U := ⟨e1,e2⟩
  have hn : ¬43 ∣ R.den := by
    intro hden
    exact (by decide : ¬43%8=1) (exact_edge_denominator_prime h ht hq (by decide) hden).1
  have ⟨hS,_⟩ := coupled_common_denominator hq
  obtain ⟨heS,heU⟩ := coupled_integral_equations hq
  let D : ZMod 43 := R.den
  let r : ZMod 43 := (R.num : ZMod 43)/D
  let s : ZMod 43 := (S.num : ZMod 43)/D
  let u : ZMod 43 := (U.num : ZMod 43)/D
  have hd : D ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff R.den 43).mp h)
  have heS' : 77*r^4+3=5*s^4 := by
    have e : (77 : ZMod 43)*(R.num : ZMod 43)^4+3*D^4=5*(S.num : ZMod 43)^4 := by
      simpa [D] using congrArg (fun z : ℤ => (z : ZMod 43)) heS
    dsimp [r,s]
    field_simp [hd]
    linear_combination e
  have heU' : 17*r^4+63=5*u^4 := by
    have e : (17 : ZMod 43)*(R.num : ZMod 43)^4+63*D^4=5*(U.num : ZMod 43)^4 := by
      simpa [D] using congrArg (fun z : ℤ => (z : ZMod 43)) heU
    dsimp [r,u]
    field_simp [hd]
    linear_combination e
  have five : (5 : ZMod 43) ≠ 0 := by decide
  have hrS : (77*r^4+3)/5 = s^4 := (div_eq_iff five).mpr (by rw [heS']; ring)
  have hrU : (17*r^4+63)/5 = u^4 := (div_eq_iff five).mpr (by rw [heU']; ring)
  have hdq : (R.den : ℚ) ≠ 0 := by exact_mod_cast R.den_ne_zero
  have hclear : t*(R.den : ℚ)^4 = (1309 : ℚ)*(R.num : ℚ)^4 := by
    calc
      _ = (1309*((R.num : ℚ)/(R.den : ℚ))^4)*(R.den : ℚ)^4 := by
        rw [Rat.num_div_den, ←ht]
      _ = _ := by field_simp [hdq]
  have factor_mod (k c : ℤ) {w : ℚ} (hw : t+(k : ℚ)=(c : ℚ)*w^2) :
      IsSquare ((c : ZMod 43)*(1309*r^4+(k : ZMod 43))) := by
    let m : ℤ := c*(1309*R.num^4+k*(R.den : ℤ)^4)
    have hm : IsSquare m := by
      apply Rat.isSquare_intCast_iff.mp
      apply (isSquare_iff_exists_sq _).mpr
      refine ⟨(c : ℚ)*w*(R.den : ℚ)^2, ?_⟩
      push_cast [m]
      linear_combination (c : ℚ)*(R.den : ℚ)^4*hw-(c : ℚ)*hclear
    have hmod := hm.map (Int.castRingHom (ZMod 43))
    have hpow : IsSquare (D^4) := (isSquare_iff_exists_sq _).mpr ⟨D^2,by ring⟩
    have em : (m : ZMod 43)/D^4 = (c : ZMod 43)*(1309*r^4+(k : ZMod 43)) := by
      have hd' : (R.den : ZMod 43) ≠ 0 := hd
      dsimp [m,r,D]
      push_cast
      field_simp [hd']
    exact em ▸ hmod.div hpow
  obtain ⟨w1,hw1⟩ := h.2.2.2.2.1 1
  obtain ⟨w2,hw2⟩ := h.2.2.2.2.1 2
  change t+2499*1 = ((238 : ℕ) : ℚ)*w1^2 at hw1
  change t+99*1 = ((22 : ℕ) : ℚ)*w2^2 at hw2
  norm_num only [mul_one,Nat.cast_ofNat] at hw1 hw2
  have h43 : r^4 = 1 := exact_factor_test43 r (by rw [hrS]; exact fourth_test s)
    (by rw [hrU]; exact fourth_test u)
    (square_test_of_square (factor_mod 2499 238 (by exact_mod_cast hw1)))
    (square_test_of_square (factor_mod 99 22 (by exact_mod_cast hw2)))
  obtain ⟨hRatio,hSn⟩ := normalized_ratio_mod43 r s h43 heS'
  have hSnumZ : (S.num : ZMod 43) ≠ 0 := by
    intro hz
    exact hSn (by dsimp [s]; rw [hz,zero_div])
  have hSnum : (S.num : ℚ) ≠ 0 := by
    intro hz
    have hz' : S.num = 0 := by exact_mod_cast hz
    exact hSnumZ (by rw [hz']; norm_num)
  have hx : quotientX (models 0) (roots R S U) = (((2*R.num : ℤ) : ℚ)/(S.num : ℚ))^2 := by
    change (R/(S/2))^2 = _
    calc
      _ = (((R.num : ℚ)/(R.den : ℚ))/(((S.num : ℚ)/(S.den : ℚ))/2))^2 := by
        rw [Rat.num_div_den, Rat.num_div_den]
      _ = _ := by
        rw [←hS]
        push_cast
        field_simp [hSnum,hdq]
  have hY := (maps_to_genus_two hq 0).1
  rw [hx] at hY
  have hRatio' : (((2*R.num : ℤ) : ZMod 43)^2) = (S.num : ZMod 43)^2 := by
    push_cast
    dsimp [r,s] at hRatio
    field_simp [hd] at hRatio
    linear_combination hRatio
  have h1 := b (2*R.num) S.num _ hSnumZ hRatio' hY
  rw [←hx] at h1
  exact hc.mp ((quotient_abscissa_one hq 0).mp h1)

#print axioms exact_factor_test43
#print axioms good43
#print axioms normalized_ratio_mod43
#print axioms edge_collision_of_disk01

end MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians
