import MagicSquareResearch.Center
import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.ZMod.Units

/-! Squares in the five automatic positions and a norm-class obstruction modulo 7. -/

namespace MagicSquares.Witness.GaussianPair

open MagicSquareCenter

theorem edge_roots (r s t w : ℤ) :
    let center := (r^2+s^2)*(t^2+w^2)
    let a := (r^2-s^2)*(2*t*w)
    let b := (2*r*s)*(t^2-w^2)
    let plusReal := r*t-s*w
    let plusImag := r*w+s*t
    let minusReal := r*t+s*w
    let minusImag := s*t-r*w
    grid center a b 0 1 = (plusReal-plusImag)^2 ∧
      grid center a b 2 1 = (plusReal+plusImag)^2 ∧
      grid center a b 1 0 = (minusReal+minusImag)^2 ∧
      grid center a b 1 2 = (minusReal-minusImag)^2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> simp [grid] <;> ring

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem norm_table : ∀ r s : ZMod 7, ¬IsSquare (r^2+s^2) →
    ((r^2-s^2)/(r^2+s^2)=2 ∨ (r^2-s^2)/(r^2+s^2)=-2) ∧
    ((2*r*s)/(r^2+s^2)=2 ∨ (2*r*s)/(r^2+s^2)=-2) := by
  unfold IsSquare
  decide +kernel

private theorem corner_table : ∀ a c : ZMod 7, (a=2 ∨ a= -2) → (c=2 ∨ c= -2) →
    ¬(IsSquare (1+a*c) ∧ IsSquare (1-a*c)) := by
  unfold IsSquare
  decide +kernel

private theorem not_both_mod_seven {h k a c : ZMod 7} (hh : h ≠ 0) (hk : k ≠ 0)
    (hs : IsSquare (h*k)) (ha : a/h=2 ∨ a/h= -2) (hc : c/k=2 ∨ c/k= -2) :
    ¬(IsSquare (h*k+a*c) ∧ IsSquare (h*k-a*c)) := by
  rintro ⟨hp,hm⟩
  have ep : (h*k+a*c)/(h*k)=1+(a/h)*(c/k) := by field_simp
  have em : (h*k-a*c)/(h*k)=1-(a/h)*(c/k) := by field_simp
  exact corner_table _ _ ha hc ⟨ep ▸ hp.div hs,em ▸ hm.div hs⟩

theorem nonsquare_norm_obstruction {r s t w h k e : ℤ}
    (hr : r^2+s^2=h) (ht : t^2+w^2=k) (he : e^2=h*k)
    (nh : ¬ IsSquare (h : ZMod 7)) (nk : ¬ IsSquare (k : ZMod 7)) :
    let a := (r^2-s^2)*(2*t*w)
    let b := (2*r*s)*(t^2-w^2)
    ¬(IsSquare (e^2+a) ∧ IsSquare (e^2-a)) ∧
      ¬(IsSquare (e^2+b) ∧ IsSquare (e^2-b)) := by
  dsimp only
  have rh : (r:ZMod 7)^2+(s:ZMod 7)^2=(h:ZMod 7) := by
    simpa using congrArg (fun x : ℤ => (x:ZMod 7)) hr
  have tk : (t:ZMod 7)^2+(w:ZMod 7)^2=(k:ZMod 7) := by
    simpa using congrArg (fun x : ℤ => (x:ZMod 7)) ht
  have ee : (e:ZMod 7)^2=(h:ZMod 7)*(k:ZMod 7) := by
    simpa using congrArg (fun x : ℤ => (x:ZMod 7)) he
  have hh : (h:ZMod 7) ≠ 0 := by intro h0; exact nh (by rw [h0]; exact IsSquare.zero)
  have hk : (k:ZMod 7) ≠ 0 := by intro h0; exact nk (by rw [h0]; exact IsSquare.zero)
  have hsq : IsSquare ((h:ZMod 7)*(k:ZMod 7)) := ⟨e,by rw [←ee,pow_two]⟩
  obtain ⟨hro,hre⟩ := norm_table (r:ZMod 7) (s:ZMod 7) (by rwa [rh])
  obtain ⟨hto,hte⟩ := norm_table (t:ZMod 7) (w:ZMod 7) (by rwa [tk])
  rw [rh] at hro hre
  rw [tk] at hto hte
  have close (a c : ℤ) (ha : (a:ZMod 7)/(h:ZMod 7)=2 ∨ (a:ZMod 7)/(h:ZMod 7)= -2)
      (hc : (c:ZMod 7)/(k:ZMod 7)=2 ∨ (c:ZMod 7)/(k:ZMod 7)= -2) :
      ¬(IsSquare (e^2+a*c) ∧ IsSquare (e^2-a*c)) := by
    rintro ⟨hp,hm⟩
    apply not_both_mod_seven hh hk hsq ha hc
    exact ⟨by simpa [ee] using hp.map (Int.castRingHom (ZMod 7)),
      by simpa [ee] using hm.map (Int.castRingHom (ZMod 7))⟩
  exact ⟨close _ _ (by simpa using hro) (by simpa using hte),
    close _ _ (by simpa using hre) (by simpa using hto)⟩

private theorem no_isotropic_pair : ∀ x y : ZMod 7, x^2+y^2=0 → x=0 ∧ y=0 := by decide +kernel

private theorem no_seven_divisor {r s m : ℤ} (h : r^2+s^2=73*m^2)
    (hp : ((r^2-s^2).natAbs).Coprime ((2*r*s).natAbs)) : ¬(7:ℤ) ∣ m := by
  intro hm
  have hm' := (ZMod.intCast_zmod_eq_zero_iff_dvd m 7).mpr hm
  have h0 : (r:ZMod 7)^2+(s:ZMod 7)^2=0 := by
    simpa [hm'] using congrArg (fun x : ℤ => (x:ZMod 7)) h
  obtain ⟨hr,hs⟩ := no_isotropic_pair _ _ h0
  have ho : (7:ℤ) ∣ r^2-s^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (by simp [hr,hs])
  have hv : (7:ℤ) ∣ 2*r*s := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (by simp [hr])
  exact (by decide : ¬ (7:ℕ) ∣ 1) (hp.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp ho) (Int.natCast_dvd.mp hv))

private theorem no_norm73 : ∀ m : ZMod 7, m ≠ 0 → ¬IsSquare (73*m^2) := by
  unfold IsSquare
  decide +kernel

/-- In the squarefree class 73, each opposite corner pair contains a
nonsquare, independently of the size of the two hypotenuses. -/
theorem class73_obstruction {r s t w m n e : ℤ}
    (hr : r^2+s^2=73*m^2) (ht : t^2+w^2=73*n^2)
    (hp : (r^2-s^2).natAbs.Coprime (2*r*s).natAbs)
    (hq : (t^2-w^2).natAbs.Coprime (2*t*w).natAbs)
    (he : e^2=(73*m^2)*(73*n^2)) :
    let a := (r^2-s^2)*(2*t*w)
    let b := (2*r*s)*(t^2-w^2)
    ¬(IsSquare (e^2+a) ∧ IsSquare (e^2-a)) ∧
      ¬(IsSquare (e^2+b) ∧ IsSquare (e^2-b)) := by
  have h (u : ℤ) (hu : ¬(7:ℤ) ∣ u) : ¬IsSquare ((73*u^2:ℤ):ZMod 7) := by
    push_cast
    apply no_norm73
    exact fun h0 => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h0)
  exact nonsquare_norm_obstruction hr ht he (h _ (no_seven_divisor hr hp)) (h _ (no_seven_divisor ht hq))

#print axioms edge_roots
#print axioms nonsquare_norm_obstruction
#print axioms class73_obstruction

end MagicSquares.Witness.GaussianPair
