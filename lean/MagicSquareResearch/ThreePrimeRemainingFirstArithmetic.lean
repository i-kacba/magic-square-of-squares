import MagicSquareResearch.ThreePrimeStageTwoArithmetic

/-! Integer consequences of the four remaining first-stage combinations. -/
namespace ThreePrimeResidual.RemainingFirst

theorem two_edges_opposite {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (D : p^2 < q*r) (Eq : q^4 < 2*p^3) (Er : r^4 < 2*p^3) : False := by
  have E := mul_lt_mul'' Eq Er (by positivity) (by positivity)
  have D4 := pow_lt_pow_left₀ D (show 0≤p^2 by positivity) (by decide : (4:ℕ)≠0)
  have B : p^2 < 4 := by
    apply lt_of_mul_lt_mul_left (a:=p^6) _ (by positivity)
    nlinarith only [D4,E]
  have low := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) P 2
  omega

theorem two_edges_first_corner {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (C : p^16 < 4*(q^2*r^2)^2) (Eq : q^4 < 2*p*r^2)
    (Er : r^4 < 2*p^3*q^2) : False := by
  have E := mul_lt_mul'' Eq Er (by positivity) (by positivity)
  have qr : q^2*r^2 < 4*p^4 := by
    apply lt_of_mul_lt_mul_left (a:=q^2*r^2) _ (by positivity)
    nlinarith only [E]
  have qr2 := pow_lt_pow_left₀ qr (show 0≤q^2*r^2 by positivity) (by decide : (2:ℕ)≠0)
  have B : p^8 < 64 := by
    apply lt_of_mul_lt_mul_left (a:=p^8) _ (by positivity)
    have H := mul_lt_mul_of_pos_left qr2 (by decide : (0:ℤ)<4)
    nlinarith only [C,H]
  have low := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) P 8
  omega

theorem two_corners_last_edge {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (Cp : p^16 < 4*(q^2*r^2)^2) (Cq : q^12 < 4*(p^4*r^2)^2)
    (Er : r^4 < 2*p^3*q) : False := by
  have first := mul_lt_mul_of_pos_left Er (show 0<4*p^8 by positivity)
  have Qcap : q^11 < 8*p^11 := by
    apply lt_of_mul_lt_mul_left (a:=q) _ (by positivity)
    nlinarith only [Cq,first]
  have qSmall : q<2*p := by
    by_contra! h
    have H := pow_le_pow_left₀ (show 0≤2*p by positivity) h 11
    have pos : 0<p^11 := by positivity
    nlinarith only [H,Qcap,pos]
  have second := mul_lt_mul_of_pos_left Er (show 0<4*q^4 by positivity)
  have third := pow_lt_pow_left₀ qSmall (show 0≤q by positivity) (by decide : (5:ℕ)≠0)
  have PCap : p^8 < 256 := by
    apply lt_of_mul_lt_mul_left (a:=p^8) _ (by positivity)
    have H := mul_lt_mul_of_pos_left third (show 0<8*p^3 by positivity)
    nlinarith only [Cp,second,H]
  have low := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) P 8
  omega

theorem opposite_middle_corner_last_edge {p q r : ℤ} (P : 5≤p) (Q : 5≤q) (R : 5≤r)
    (D : p^2 < q*r) (Cq : q^12 < 4*(p^4*r^2)^2)
    (Er : r^4 < 2*p*q) : False := by
  have D4 := pow_lt_pow_left₀ D (show 0≤p^2 by positivity) (by decide : (4:ℕ)≠0)
  have first := mul_lt_mul_of_pos_left D4 (show 0<4*r^4 by positivity)
  have Qcap : q^8 < 4*r^8 := by
    apply lt_of_mul_lt_mul_left (a:=q^4) _ (by positivity)
    nlinarith only [Cq,first]
  have qSmall : q<2*r := by
    by_contra! h
    have H := pow_le_pow_left₀ (show 0≤2*r by positivity) h 8
    have pos : 0<r^8 := by positivity
    nlinarith only [H,Qcap,pos]
  have second := pow_lt_pow_left₀ Er (show 0≤r^4 by positivity) (by decide : (2:ℕ)≠0)
  have third := mul_lt_mul_of_pos_left D (show 0<4*q^2 by positivity)
  have Rcap : r^7<4*q^3 := by
    apply lt_of_mul_lt_mul_left (a:=r) _ (by positivity)
    nlinarith only [second,third]
  have fourth := pow_lt_pow_left₀ qSmall (show 0≤q by positivity) (by decide : (3:ℕ)≠0)
  have B : r^4 < 32 := by
    apply lt_of_mul_lt_mul_left (a:=r^3) _ (by positivity)
    nlinarith only [Rcap,fourth]
  have low := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) R 4
  omega

#print axioms two_edges_opposite
#print axioms two_edges_first_corner
#print axioms two_corners_last_edge
#print axioms opposite_middle_corner_last_edge
end ThreePrimeResidual.RemainingFirst
