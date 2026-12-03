import MagicSquareResearch.EdgePoleCenterDen
import MagicSquareResearch.EdgeJ01GridBridge
import MagicSquareResearch.DenominatorHeight
import MagicSquareResearch.ResidueBranches
import MagicSquareResearch.WitnessDescent
import MagicSquareResearch.GridCollisions

/-! Transfer from the 24/25 edge parameter to the integer center root. -/
namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness MagicSquares.Witness.EdgeSieve
open MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan

/-- Either of the two opposite edge pairs may be fixed. -/
def EdgePair (a b u w : ℤ) := (u=a+b ∧ w=a-b) ∨ (u=a-b ∧ w=a+b)

theorem edge_to_six {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) :
    InRangeSixSquares (25*normalizedCorner e w) := by
  obtain ⟨hs,hd⟩ := six_squares_of_centered_edge he sq
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [normalizedCorner,sub_div] using hs (by simpa [normalizedCorner,add_div] using fixed)
  · simpa [normalizedCorner,add_div] using hd (by simpa [normalizedCorner,sub_div] using fixed)

private theorem fixed_fifth {e : ℕ} {u : ℤ} (he : 0<e)
    (fixed : |normalizedCorner e u|=24/25) : 5 ∣ e := by
  have E := congrArg Rat.den fixed
  rw [Rat.den_abs_eq_den,corner_den he] at E
  have d : 25∣e^2 := by
    rw [show (24/25:ℚ).den=25 by decide +kernel] at E
    rw [←E]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  exact (by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5∣25).trans d)

theorem scaled_edge {f : ℕ} (fp : 0<f) (u : ℤ) :
    25*normalizedCorner (5*f) u=normalizedCorner f u := by
  have f0 : (f:ℚ)≠0 := by exact_mod_cast fp.ne'
  unfold normalizedCorner
  push_cast
  field_simp [f0]
  <;> ring

private theorem fixed_value {f : ℕ} {u : ℤ} (fp : 0<f)
    (fixed : |normalizedCorner (5*f) u|=24/25) :
    u=24*(f:ℤ)^2 ∨ u= -(24*(f:ℤ)^2) := by
  have s := (abs_eq (by norm_num : (0:ℚ)≤24/25)).mp fixed
  have z : ((5*f:ℕ):ℚ)^2≠0 := by positivity
  rcases s with s|s
  · left
    have H := (div_eq_iff z).mp s
    push_cast at H
    exact_mod_cast (show (u:ℚ)=24*(f:ℚ)^2 by linear_combination H)
  · right
    have H := (div_eq_iff z).mp s
    push_cast at H
    exact_mod_cast (show (u:ℚ)= -(24*(f:ℚ)^2) by linear_combination H)

theorem noncollision {f : ℕ} {a b u w : ℤ} (fp : 0<f)
    (ha : a≠0) (hb : b≠0) (pair : EdgePair a b u w)
    (fixed : |normalizedCorner (5*f) u|=24/25) : (normalizedCorner f w)^2≠576 := by
  intro H
  have z : (f:ℚ)^2≠0 := by positivity
  have h : (normalizedCorner f w-24)*(normalizedCorner f w+24)=0 := by linear_combination H
  have W : w=24*(f:ℤ)^2 ∨ w= -(24*(f:ℤ)^2) := by
    rcases mul_eq_zero.mp h with h|h
    · left
      have hw : normalizedCorner f w=24 := by linarith
      exact_mod_cast (div_eq_iff z).mp hw
    · right
      have hw : normalizedCorner f w= -24 := by linarith
      have eq := (div_eq_iff z).mp hw
      exact_mod_cast (show (w:ℚ)= -(24*(f:ℚ)^2) by linear_combination eq)
  have U := fixed_value fp fixed
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- On every scale the quartic denominator divides one fifth of the center root. -/
theorem center_pole_divisor {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) :
    ∃ f D : ℕ, e=5*f ∧ 1<D ∧ D∣f ∧
      ∀ p : ℕ, p.Prime → p∣D → PolePrime p ∧
        (normalizedCorner f w).den.factorization p=2*D.factorization p := by
  obtain ⟨f,rfl⟩ := fixed_fifth he fixed
  have fp : 0<f := by omega
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff sq).mp inj
  have H := edge_to_six he sq pair fixed
  rw [scaled_edge fp] at H
  obtain ⟨D,Dp,Dd,pr⟩ := six_square_pole_divisor H.1 H.2.1 H.2.2 (noncollision fp ha hb pair fixed)
  have fd : D^2∣f^2 := Dd.trans (by
    rw [corner_den fp]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))
  exact ⟨f,D,rfl,Dp,(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp fd,pr⟩

/-- Primitivity makes the denominator of the opposite edge exactly f². -/
theorem primitive_edge_den {f : ℕ} {a b u w : ℤ} (fp : 0<f)
    (prim : Primitive (grid (((5*f:ℕ):ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid (((5*f:ℕ):ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner (5*f) u|=24/25) :
    (normalizedCorner f w).den=f^2 := by
  have odd := primitive_center_odd prim sq
  have cop : Nat.Coprime (f^2) w.natAbs := by
    apply Nat.coprime_of_dvd'
    intro p hp pf2 pw
    exfalso
    have pf := hp.dvd_of_dvd_pow pf2
    have pe : p∣5*f := pf.trans (dvd_mul_left ..)
    have h2 : p≠2 := by
      rintro rfl
      rcases pe with ⟨j,hj⟩
      rcases odd with ⟨k,hk⟩
      omega
    have pz : (p:ℤ) ∣ (f:ℤ)^2 := by exact_mod_cast pf2
    have du : (p:ℤ) ∣ u := by
      rcases fixed_value fp fixed with h|h <;> rw [h]
      · exact dvd_mul_of_dvd_right pz _
      · exact dvd_neg.mpr (dvd_mul_of_dvd_right pz _)
    have dw : (p:ℤ) ∣ w := Int.natCast_dvd.mpr pw
    have hab := primitive_center_prime_not_dvd_both_offsets prim hp pe
    have no := no_two_directions (i:=2) (j:=3) hp h2 (by decide) hab
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no ⟨du,dw⟩
    · exact no ⟨dw,du⟩
  rw [corner_den fp,cop.gcd_eq_one,Nat.div_one]

/-- All other prime factors of a primitive root are 1 modulo 8, including
prime factors of f outside the quartic denominator. In particular 5 occurs just once. -/
theorem primitive_fifth_support {f : ℕ} {a b u w : ℤ} (fp : 0<f)
    (prim : Primitive (grid (((5*f:ℕ):ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid (((5*f:ℕ):ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner (5*f) u|=24/25) :
    (∀ p : ℕ, p.Prime → p∣f → p%8=1) ∧ ¬5∣f := by
  have every (p : ℕ) (hp : p.Prime) (d : p∣f) : p%8=1 := by
    have d2 : (p:ℤ) ∣ (f:ℤ)^2 := by exact_mod_cast (d.trans (dvd_pow_self f (by decide : 2≠0)))
    have du : (p:ℤ) ∣ u := by
      rcases fixed_value fp fixed with h|h <;> rw [h]
      · exact dvd_mul_of_dvd_right d2 _
      · exact dvd_neg.mpr (dvd_mul_of_dvd_right d2 _)
    apply primitive_center_edge_prime_mod_eight hp (d.trans (dvd_mul_left ..)) prim sq
    rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact Or.inl du
    · exact Or.inr du
  exact ⟨every,fun d => (by decide : ¬5%8=1) (every 5 (by decide) d)⟩

#print axioms primitive_fifth_support
#print axioms center_pole_divisor
#print axioms primitive_edge_den
end MagicSquareCenter.EdgePole
