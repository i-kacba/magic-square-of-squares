import MagicSquareResearch.TripleLightSixAllHalf
import MagicSquareResearch.EFERungeCompositeComponent

/-! The corner obstruction uses full coprime tag-block norms. -/
namespace MagicSquareCenter.TripleLightSixAllHalf
open ThreePrimeResidual
open EFERunge (component_at_divisor units_at_coprime_norm)
open ThreePrimeResidual.SharedCornerBalanced (Fits projection_reduce)
open ThreePrimeResidual.SharedEdge.Balanced (Sign signed_pair weight)

private theorem component_eq {m : ℕ} {P Q R : G} (C : Component m P)
    (Qunit : IsUnit (C.f Q)) {s : ℤ}
    (E : (offset (lightWord P Q R) : ZMod (m^2)) =
      (s : ZMod (m^2)) * (offset (lightWord Q P R) : ZMod (m^2))) :
    C.f (R^8) = -(s : ZMod (m^2)) * C.f (star (R^8)) := by
  let A := (star P)^4*Q^4
  have U : IsUnit (C.f A) := by
    simp only [A,map_mul,map_pow]
    exact (C.other.pow 4).mul (Qunit.pow 4)
  have H8 : C.f P^8=0 := by
    rw [show 8=2*4 by decide,pow_mul,C.kill,zero_pow (by decide)]
  have kill : C.f (star A)^2 = 0 := by
    simp only [A,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,
      Nat.reduceMul,H8,zero_mul,mul_zero]
  have F : lightWord P Q R = A*R^4 := by simp [A,lightWord,mul_pow]
  have H : lightWord Q P R = star (A*(star R)^4) := by
    simp only [A,lightWord,star_mul,star_pow,star_star,mul_pow]
    ring
  have signed (W : G) : offset (star W) = -offset W := by
    rw [offset,←star_pow,Zsqrtd.im_star]
    rfl
  rw [F,H,signed] at E
  have E' : (1 : ZMod (m^2)) * (offset (A*R^4) : ZMod (m^2)) =
      ((-s : ℤ) : ZMod (m^2)) * (offset (A*(star R)^4) : ZMod (m^2)) := by
    simpa only [one_mul,Int.cast_neg,mul_neg,neg_mul] using E
  have J := projection_reduce C.f U kill (c:=1) (d:= -s) (by simpa using E')
  simpa only [Int.cast_one,Int.cast_neg,one_mul,←map_pow,←pow_mul,Nat.reduceMul,star_pow] using J

private theorem component_coord {m : ℕ} (odd : Odd m) (f : G →+* ZMod (m^2))
    {Z : G} {s : ℤ} (S : Sign s) (E : f Z = -(s : ZMod (m^2)) * f (star Z)) :
    ((m^2 : ℕ):ℤ) ∣ if s=1 then Z.re else Z.im := by
  have two : IsUnit (2 : ZMod (m^2)) := by
    exact (ZMod.isUnit_iff_coprime 2 (m^2)).mpr (odd.coprime_two_left.pow_right 2)
  rcases S with T|T
  · rw [T,if_pos rfl]
    have I : Z+star Z=(2:G)*(Z.re:ℤ) := by
      ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
      ring
    have H := congrArg f I
    have E' : f Z = -f (star Z) := by simpa [T] using E
    simp only [map_add,map_mul,map_ofNat,map_intCast,E',neg_add_cancel] at H
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (two.mul_right_inj.mp (by simpa using H.symm))
  · rw [T,if_neg (by decide : (-1:ℤ)≠1)]
    let J : G := ⟨0,1⟩
    have JJ : J*(-J)=1 := by decide
    have ju : IsUnit (f J) := IsUnit.of_mul_eq_one (f (-J))
      (by simpa only [map_mul,map_one] using congrArg f JJ)
    have I : Z-star Z=(2:G)*J*(Z.im:ℤ) := by
      ext <;> simp [J,Zsqrtd.re_mul,Zsqrtd.im_mul]
      ring
    have H := congrArg f I
    have E' : f Z = f (star Z) := by simpa [T] using E
    simp only [map_sub,map_mul,map_ofNat,map_intCast,E',sub_self] at H
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      ((two.mul ju).mul_right_inj.mp (by simpa using H.symm))

/-- The smallest tag norm gives a contradiction for pairwise coprime
primitive odd blocks. The moduli are the squares of the whole norms. -/
theorem composite_corner_excluded {p q r : ℕ}
    (pq : p.Coprime q) (ro : Odd r) (po : Odd p) (qo : Odd q)
    (r1 : 1 < r) (rp : r < p) (rq : r < q)
    {P Q R : G} (NP : normZ P = p) (NQ : normZ Q = q) (NR : normZ R = r)
    (PP : EFEComposite.Primitive P) (QP : EFEComposite.Primitive Q)
    (RP : EFEComposite.Primitive R)
    {a b : ℤ} {heavy j k : Fin 4} (jh : j ≠ heavy) (kh : k ≠ heavy) (hc : heavy.val < 2)
    (F : Fits (lightWord P Q R) a b j) (G' : Fits (lightWord Q P R) a b k)
    (H : Fits (heavyWord P Q R) a b heavy) : False := by
  obtain ⟨C⟩ := component_at_divisor PP (by rw [NP]; exact_mod_cast po)
    (show (p:ℤ) ∣ normZ P by rw [NP])
  obtain ⟨D⟩ := component_at_divisor QP (by rw [NQ]; exact_mod_cast qo)
    (show (q:ℤ) ∣ normZ Q by rw [NQ])
  have qu := (units_at_coprime_norm (c:=Q) C.f (by simpa [NQ] using pq)).1
  have pu := (units_at_coprime_norm (c:=P) D.f (by simpa [NP] using pq.symm)).1
  obtain ⟨s,S,E⟩ := signed_pair F G' jh kh
  have w (i : Fin 4) : weight heavy i=1 := by simp [weight,show ¬2≤heavy.val by omega]
  simp only [w,Int.cast_one,mul_one,one_mul] at E
  have dv (n : ℤ) (M : n ∣ offset (heavyWord P Q R)) : n ∣ directions a b heavy := by
    rcases abs_eq_abs.mp H with e|e
    · rwa [←e]
    · have eq : directions a b heavy = -(offset (heavyWord P Q R)) := by omega
      exact eq ▸ dvd_neg.mpr M
  have A := E (p^2) (dv _ (heavy_dvd (Q:=Q) (R:=R) NP))
  have B := E (q^2) (dv _ (by rw [heavyWord_swap₁]; exact heavy_dvd (Q:=P) (R:=R) NQ))
  have B' : (offset (lightWord Q P R):ZMod (q^2)) =
      (s:ZMod (q^2))*(offset (lightWord P Q R):ZMod (q^2)) := by
    rcases S with T|T
    · rw [T] at B ⊢
      push_cast at B ⊢
      linear_combination -B
    · rw [T] at B ⊢
      push_cast at B ⊢
      linear_combination B
  let z := if s=1 then (R^8).re else (R^8).im
  have zp : ((p^2 : ℕ):ℤ) ∣ z := component_coord po C.f S (component_eq C qu A)
  have zq : ((q^2 : ℕ):ℤ) ∣ z := component_coord qo D.f S (component_eq D pu B')
  have axes := EFEComposite.pow_off_axes RP (by rw [NR]; exact_mod_cast ro)
    (by rw [NR]; exact_mod_cast r1) (by decide : 0<8)
  have zn : z≠0 := by
    unfold z
    split
    · exact axes.1
    · exact axes.2
  have N := normZ_pow R 8
  rw [NR,normZ] at N
  have bound : |z|≤(r:ℤ)^4 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,←pow_mul,show 4*2=8 by decide]
    unfold z
    split <;> nlinarith only [N,sq_nonneg (R^8).re,sq_nonneg (R^8).im]
  have L : p^2 * q^2 ∣ z.natAbs :=
    ((pq.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp zp) (Int.natCast_dvd.mp zq)
  have M : (p:ℤ)^2*(q:ℤ)^2 ≤ |z| := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr zn) L
  have T : (p:ℤ)*q ≤ (r:ℤ)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,←pow_mul]
    exact M.trans bound
  have rp' : (r:ℤ)<p := by exact_mod_cast rp
  have rq' : (r:ℤ)<q := by exact_mod_cast rq
  have Rpos : (0:ℤ)<r := by exact_mod_cast (show 0<r by omega)
  apply (not_lt_of_ge T)
  rw [pow_two]
  calc
    (r:ℤ)*r < (p:ℤ)*r := mul_lt_mul_of_pos_right rp' Rpos
    _ < (p:ℤ)*q := mul_lt_mul_of_pos_left rq' (Rpos.trans rp')

#print axioms composite_corner_excluded
end MagicSquareCenter.TripleLightSixAllHalf

