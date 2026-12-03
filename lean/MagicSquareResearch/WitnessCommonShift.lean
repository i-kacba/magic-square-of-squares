
import MagicSquareResearch.WitnessFiveRoot

/-! Common translations of cell values and their split elliptic projections. -/

namespace MagicSquares.Witness.CommonShift

def shift (g : Fin 3 → Fin 3 → ℚ) (t : ℚ) : Fin 3 → Fin 3 → ℚ :=
  fun i j => g i j + t

theorem lines_iff (g : Fin 3 → Fin 3 → ℚ) (s t : ℚ) :
    FiveRoot.Lines (shift g t) (s+3*t) ↔ FiveRoot.Lines g s := by
  simp only [FiveRoot.Lines, Fin.sum_univ_three, shift]
  constructor <;> rintro ⟨hr,hc,hd,ha⟩ <;> refine ⟨?_,?_,?_,?_⟩
  all_goals first
    | intro i; linarith only [hr i]
    | intro i; linarith only [hc i]
    | linarith only [hd]
    | linarith only [ha]

theorem differences (g : Fin 3 → Fin 3 → ℚ) (t : ℚ) (i j k l : Fin 3) :
    shift g t i j-shift g t k l = g i j-g k l := by
  unfold shift
  ring

theorem distinct_iff (g : Fin 3 → Fin 3 → ℚ) (t : ℚ) :
    (shift g t).Injective2 ↔ g.Injective2 := by
  unfold Function.Injective2
  simp [shift]

def cubic (u v x y : ℚ) : Prop := y^2 = x*(x+u)*(x+v)

theorem triple_projection (t c₀ c₁ c₂ p q r d : ℚ) (hd : d≠0)
    (hp : t+c₀=p^2) (hq : t+c₁=q^2) (hr : t+c₂=r^2) :
    cubic ((c₁-c₀)/d^2) ((c₂-c₀)/d^2) ((t+c₀)/d^2) (p*q*r/d^3) := by
  unfold cubic
  have H (c : ℚ) : (t+c₀)/d^2+(c-c₀)/d^2=(t+c)/d^2 := by
    rw [← add_div]
    congr 1
    ring
  rw [H, H, hp, hq, hr]
  field_simp

/-- A rank and torsion computation can supply the zero-ordinate premise.
It then excludes simultaneous positive squares in the selected slots. -/
theorem excluded_triple (t c₀ c₁ c₂ d : ℚ) (hd : d≠0)
    (hzero : ∀ x y, cubic ((c₁-c₀)/d^2) ((c₂-c₀)/d^2) x y → y=0)
    (h₀ : 0<t+c₀) (h₁ : 0<t+c₁) (h₂ : 0<t+c₂) :
    ¬ (IsSquare (t+c₀) ∧ IsSquare (t+c₁) ∧ IsSquare (t+c₂)) := by
  rintro ⟨H₀,H₁,H₂⟩
  obtain ⟨p,hp⟩ := (isSquare_iff_exists_sq _).mp H₀
  obtain ⟨q,hq⟩ := (isSquare_iff_exists_sq _).mp H₁
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp H₂
  rw [hp] at h₀
  rw [hq] at h₁
  rw [hr] at h₂
  have hpn : p ≠ 0 := by intro h; simp [h] at h₀
  have hqn : q ≠ 0 := by intro h; simp [h] at h₁
  have hrn : r ≠ 0 := by intro h; simp [h] at h₂
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero hpn hqn) hrn) (pow_ne_zero _ hd))
    (hzero _ _ (triple_projection t c₀ c₁ c₂ p q r d hd hp hq hr))

theorem clear_root_denominator (t c r d : ℚ) (n : ℤ)
    (h : t+c=r^2) (hn : d*r=(n:ℚ)) :
    d^2*(t+c)=(n:ℚ)^2 := by
  rw [h, ← mul_pow, hn]

theorem bremner_exclusion (t : ℚ)
    (hzero : ∀ x y, cubic 24276 79674 x y → y=0)
    (ha : 0<t+42025) (hb : 0<t+139129) (hc : 0<t+360721) :
    ¬ (IsSquare (t+42025) ∧ IsSquare (t+139129) ∧ IsSquare (t+360721)) := by
  apply excluded_triple t 42025 139129 360721 2 (by norm_num) _ ha hb hc
  norm_num
  exact hzero


def marked (m : Fin 9 → Bool) : ℕ := (Finset.univ.filter fun i => m i = true).card

def avoids (m : Fin 9 → Bool) (a b c : Fin 9) : Prop :=
  ¬ (m a = true ∧ m b = true ∧ m c = true)

instance (m : Fin 9 → Bool) (a b c : Fin 9) : Decidable (avoids m a b c) :=
  inferInstanceAs (Decidable (¬ (m a = true ∧ m b = true ∧ m c = true)))

set_option maxHeartbeats 0 in
theorem bremner_seven_slots : ∀ m : Fin 9 → Bool, 7 ≤ marked m →
    avoids m 0 3 6 → avoids m 0 3 7 → avoids m 0 5 8 →
    avoids m 1 7 8 → avoids m 2 3 5 → avoids m 3 5 6 →
    m 0 = true ∧ m 1 = true ∧ m 2 = true ∧ m 3 = false ∧
    m 4 = true ∧ m 5 = true ∧ m 6 = true ∧ m 7 = true ∧ m 8 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem quadratic_at_most_six : ∀ m : Fin 9 → Bool,
    avoids m 0 2 5 → avoids m 3 4 6 → avoids m 1 7 8 →
    marked m ≤ 6 := by
  decide +kernel


theorem normalized_offset (c m t : ℚ) (hm : m+t≠0) :
    (c+t)/(m+t)=1+(c-m)/(m+t) := by
  field_simp
  ring

theorem quadratic_exclusion (t : ℚ)
    (hzero : ∀ x y, cubic 1400 3446 x y → y=0)
    (ha : 0<t+31969) (hb : 0<t+82369) (hc : 0<t+156025) :
    ¬ (IsSquare (t+31969) ∧ IsSquare (t+82369) ∧ IsSquare (t+156025)) := by
  apply excluded_triple t 31969 82369 156025 6 (by norm_num) _ ha hb hc
  norm_num
  exact hzero

theorem slope_pair_exclusion (t : ℚ)
    (hzero : ∀ x y, cubic 2639802 5750004 x y → y=0)
    (ha : 0<t+19600) (hb : 0<t+2659402) (hc : 0<t+5769604) :
    ¬ (IsSquare (t+19600) ∧ IsSquare (t+2659402) ∧ IsSquare (t+5769604)) := by
  apply excluded_triple t 19600 2659402 5769604 1 (by norm_num) _ ha hb hc
  norm_num
  exact hzero

set_option maxHeartbeats 0 in
theorem slope_pair_at_most_six : ∀ m : Fin 9 → Bool,
    avoids m 0 1 6 → avoids m 2 3 5 → avoids m 4 7 8 →
    marked m ≤ 6 := by
  decide +kernel


theorem quartic_projection (x a b c w : ℚ) (hx : x≠0)
    (h : w^2=x*(x+a)*(x+b)*(x+c)) :
    (a*b*c*w/x^2)^2 =
      (a*b*c/x+a*b)*(a*b*c/x+a*c)*(a*b*c/x+b*c) := by
  rw [div_pow, mul_pow, h]
  field_simp
  ring

def bremnerSeed : Fin 3 → Fin 3 → ℚ :=
  ![![139129,83521,319225], ![360721,180625,529], ![42025,277729,222121]]

def exactSquares (g : Fin 3 → Fin 3 → ℚ) (mask : Fin 3 → Fin 3 → Bool) : Prop :=
  ∀ i j, IsSquare (g i j) ↔ mask i j = true

theorem bremner_integer_control :
    let g := shift bremnerSeed 41496
    FiveRoot.Lines g 666363 ∧ (∀ i j, 0<g i j) ∧ g.Injective2 ∧
    exactSquares g ![![true,false,false], ![false,false,true], ![true,true,false]] := by
  unfold Function.Injective2 exactSquares FiveRoot.Lines
  decide +kernel

def fractionalT : ℚ := 85777261035164301/25699296100

theorem bremner_fractional_control :
    let g := shift bremnerSeed fractionalT
    fractionalT≠0 ∧ (25699296100 : ℚ) = 160310^2 ∧
    FiveRoot.Lines g (541875+3*fractionalT) ∧
    (∀ i j, 0<g i j) ∧ g.Injective2 ∧
    g 0 0=(298919351/160310)^2 ∧
    g 0 2=(306563401/160310)^2 ∧
    g 1 1=(300697849/160310)^2 ∧
    exactSquares g ![![true,false,true], ![false,true,false], ![false,false,false]] := by
  unfold Function.Injective2 exactSquares FiveRoot.Lines
  decide +kernel

#print axioms quartic_projection
#print axioms bremner_integer_control
#print axioms bremner_fractional_control
#print axioms slope_pair_at_most_six
#print axioms normalized_offset
#print axioms quadratic_exclusion
#print axioms slope_pair_exclusion
#print axioms bremner_seven_slots
#print axioms quadratic_at_most_six
#print axioms lines_iff
#print axioms differences
#print axioms distinct_iff
#print axioms triple_projection
#print axioms excluded_triple
#print axioms clear_root_denominator
#print axioms bremner_exclusion

end MagicSquares.Witness.CommonShift
