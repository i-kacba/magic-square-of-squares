import Mathlib

/-! Positive-integer combinations used by the stage-two layout proofs. -/
namespace ThreePrimeResidual.StageTwo

theorem two_quotients {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (x : p^2*q^2 < 3*r^2) (y : p^2*r^2 < 3*q^2) : False := by
  have B := mul_lt_mul'' x y (by positivity) (by positivity)
  have C : p^4 < 9 := by
    apply lt_of_mul_lt_mul_left (a:=q^2*r^2) _ (by positivity)
    linear_combination B
  have L : (5:ℤ)^4≤p^4 := pow_le_pow_left₀ (by decide) P 4
  omega

theorem quotient_corner {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (x : p^2*q^2 < 3*r^2) (c : r^12 < 4*(p^4*q^2)^2) : False := by
  have a := pow_lt_pow_left₀ x (show 0≤p^2*q^2 by positivity) (by decide : 4≠0)
  have b := mul_lt_mul_of_pos_left a (by decide : (0:ℤ)<4)
  have d := mul_lt_mul_of_pos_right c (show 0<q^4 by positivity)
  have C : q^4*r^4 < 324 := by
    apply lt_of_mul_lt_mul_left (a:=r^8) _ (by positivity)
    nlinarith only [b,d]
  have L : (5:ℤ)^4*5^4≤q^4*r^4 := by gcongr
  norm_num at L
  omega

theorem quotient_edge_pow {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (m n : ℕ) (which : (m=3 ∧ n=2) ∨ (m=4 ∧ n=2) ∨ (m=4 ∧ n=0))
    (x : p^2*q^2 < 3*r^2) (e : r^4 < 2*p^m*q^n) : False := by
  have a := pow_lt_pow_left₀ x (show 0≤p^2*q^2 by positivity) (by decide : 2≠0)
  have b := mul_lt_mul_of_pos_left e (by decide : (0:ℤ)<9)
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have C : p*q^2 < 18 := by
      apply lt_of_mul_lt_mul_left (a:=p^3*q^2) _ (by positivity)
      nlinarith only [a,b]
    have L : (5:ℤ)*5^2≤p*q^2 := by gcongr
    norm_num at L
    omega
  · have C : q^2 < 18 := by
      apply lt_of_mul_lt_mul_left (a:=p^4*q^2) _ (by positivity)
      nlinarith only [a,b]
    have L : (5:ℤ)^2≤q^2 := pow_le_pow_left₀ (by decide) Q 2
    omega
  · have C : q^4 < 18 := by
      apply lt_of_mul_lt_mul_left (a:=p^4) _ (by positivity)
      nlinarith only [a,b]
    have L : (5:ℤ)^4≤q^4 := pow_le_pow_left₀ (by decide) Q 4
    omega

theorem quotient_edge_once {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (m : ℕ) (which : m=0 ∨ m=1)
    (x : p^2*q^2 < 3*r^2) (e : r^4 < 2*p^m*q^2) : False := by
  have a := mul_lt_mul_of_pos_right x (show 0<r^2 by positivity)
  have b := mul_lt_mul_of_pos_left e (by decide : (0:ℤ)<3)
  rcases which with rfl|rfl
  · have C : p^2*r^2 < 6 := by
      apply lt_of_mul_lt_mul_left (a:=q^2) _ (by positivity)
      nlinarith only [a,b]
    have L : (5:ℤ)^2*5^2≤p^2*r^2 := by gcongr
    norm_num at L
    omega
  · have C : p*r^2 < 6 := by
      apply lt_of_mul_lt_mul_left (a:=p*q^2) _ (by positivity)
      nlinarith only [a,b]
    have L : (5:ℤ)*5^2≤p*r^2 := by gcongr
    norm_num at L
    omega

theorem first_quotient_edge {p q r : ℤ} (R : 0<r)
    (x : p^4 < 3*r^2) (e : r^4 < 2*p^4*q) (Q : 0<q) : r^2 < 6*q := by
  have H := mul_lt_mul_of_pos_right x (show 0<2*q by positivity)
  apply lt_of_mul_lt_mul_left (a:=r^2) _ (by positivity)
  nlinarith only [H,e]

theorem first_quotient_corner_edge {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (x : p^4 < 3*r^2) (e : r^4 < 2*p^4*q) (c : q^12 < 4*(p^4*r^2)^2) : False := by
  have a := pow_lt_pow_left₀ x (show 0≤p^4 by positivity) (by decide : 2≠0)
  have b := mul_lt_mul_of_pos_right a (show 0<4*r^4 by positivity)
  have E := first_quotient_edge (by positivity) x e (by positivity)
  have d := pow_lt_pow_left₀ E (show 0≤r^2 by positivity) (by decide : 4≠0)
  have f := mul_lt_mul_of_pos_left d (by decide : (0:ℤ)<36)
  have C : q^8 < 46656 := by
    apply lt_of_mul_lt_mul_left (a:=q^4) _ (by positivity)
    nlinarith only [b,c,f]
  have L : (5:ℤ)^8≤q^8 := pow_le_pow_left₀ (by decide) Q 8
  omega

theorem first_quotient_axis_edge {p q r : ℤ} (Q : 5≤q) (R : 5≤r)
    (x : p^4 < 3*r^2) (e : r^4 < 2*p^4*q) (axis : q^2 < r) : False := by
  have a := pow_lt_pow_left₀ axis (show 0≤q^2 by positivity) (by decide : 2≠0)
  have b := first_quotient_edge (by positivity) x e (by positivity)
  have C : q^3 < 6 := by
    apply lt_of_mul_lt_mul_left (a:=q) _ (by positivity)
    nlinarith only [a,b]
  have L : (5:ℤ)^3≤q^3 := pow_le_pow_left₀ (by decide) Q 3
  omega

end ThreePrimeResidual.StageTwo

