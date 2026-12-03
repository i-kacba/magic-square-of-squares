import MagicSquareResearch.EdgeDescent
import MagicSquareResearch.CornerSecant
import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.ZMod.Units

/-! Arithmetic certificates for the two quotients of the fixed slope `-3/5`. -/

namespace MagicSquares.Witness.OneDescent

open MagicSquareCornerFiber

def eplus (x y : ℚ) : Prop := y^2=x*(x-81)*(x-256)
def eminus (x y : ℚ) : Prop := y^2=(x+9)*(x+16)*(x+25)

theorem secant_plus_projection {u v p : ℚ} (hu : 0 < u) (hv : 0 < v) (hp : 0 < p)
    (hc : cubic u (-3/5)=u*p^2) (hq : MagicSquareCornerFiber.quartic u (-3/5)=u*(p*v)^2) :
    let t := 25*p/4
    let w := (25/4)^3*(p*v*(p^2-shift (-3/5)))
    eplus (t^2-144) w ∧ w ≠ 0 := by
  obtain ⟨e,hs⟩ := second_projection hu.ne' hc hq
  dsimp only at e hs ⊢
  have ht : p^2-shift (-3/5) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e
    norm_num [residue] at e
  refine ⟨?_, by positivity⟩
  unfold eplus
  norm_num [sextic, shift] at hs ⊢
  linear_combination (25/4 : ℚ)^6*hs

theorem elliptic_minus_projection {t w : ℚ} (ht : t ≠ 0)
    (h : w^2=(t^2-144)*(t^2-225)*(t^2-400)) :
    eminus (-3600/t^2) (60*w/t^3) := by
  unfold eminus
  field_simp
  linear_combination 3600*h

def uOf (x : ℚ) : ℚ := -x/(2*(x+15))
def vOf (x y : ℚ) : ℚ := y/(4*(x+15))

theorem minus_pair_products {x y : ℚ} (hx : x+15 ≠ 0) (h : eminus x y) :
    (1-uOf x)^2-(vOf x y)^2 = -x*(x+7)^2/(16*(x+15)^2) ∧
    (1+uOf x)^2-(vOf x y)^2 = -x*(x+23)^2/(16*(x+15)^2) ∧
    1-(vOf x y)^2 = -x*(x+17)^2/(16*(x+15)^2) := by
  unfold eminus at h
  unfold uOf vOf
  refine ⟨?_,?_,?_⟩
  · field_simp; linear_combination -64*h
  · field_simp; linear_combination -64*h
  · field_simp; linear_combination -16*h

def doubledMinusX (x y : ℚ) : ℚ := ((3*x^2+100*x+769)/(2*y))^2-50-2*x

theorem positive_rank_input :
    eminus 0 60 ∧ doubledMinusX 0 60 = -(128639/14400) ∧
    9*doubledMinusX 0 60+150 = 111361/1600 ∧
    (9*doubledMinusX 0 60+150).den=1600 := by
  unfold eminus
  decide +kernel

private def addMinus (p q : ℚ × ℚ) : ℚ × ℚ :=
  let s := if p.1=q.1 then (3*p.1^2+100*p.1+769)/(2*p.2)
    else (q.2-p.2)/(q.1-p.1)
  let x := s^2-50-p.1-q.1
  (x,-p.2-s*(x-p.1))

private def orbitMinus : ℕ → ℚ × ℚ
  | 0 => (0,60)
  | n+1 => addMinus (orbitMinus n) (0,60)

theorem orbit_checks : ∀ i : Fin 8,
    let q := orbitMinus i.val
    eminus q.1 q.2 ∧ (q.1=0 ∨ ¬IsSquare (-q.1)) := by
  unfold eminus
  decide +kernel

theorem short_model {x y : ℚ} (h : eminus x y) :
    (27*y)^2 = (9*x+150)^3-5211*(9*x+150)+31050 := by
  unfold eminus at h
  linear_combination 729*h

def descentForm {R : Type} [CommRing R] (a c d m n : R) : R :=
  d*m^4+a*m^2*n^2+c*n^4

def NoChart (N : ℕ) (a c d : ℤ) : Prop :=
  (∀ x y : ZMod N, y^2 ≠ descentForm (a : ZMod N) c d x 1) ∧
    (∀ x y : ZMod N, y^2 ≠ descentForm (a : ZMod N) c d 1 x)

private theorem classTwo : NoChart 25 (-337) 10368 2 := by unfold NoChart; decide +kernel
private theorem classThree : NoChart 81 (-337) 6912 3 := by unfold NoChart; decide +kernel
private theorem classSix : NoChart 81 (-337) 3456 6 := by unfold NoChart; decide +kernel
private theorem classFive : NoChart 32 674 6125 5 := by unfold NoChart; decide +kernel

private theorem noProjective {q e : ℕ} (hq : q.Prime) (he : 0 < e) {a c d : ℤ}
    (h : NoChart (q^e) a c d) {m n y : ℤ} (hc : m.natAbs.Coprime n.natAbs) :
    y^2 ≠ descentForm a c d m n := by
  intro hy
  let R := ZMod (q^e)
  have hr : (y:R)^2 = descentForm (a:R) c d (m:R) n := by
    simpa [R, descentForm] using congrArg (fun z : ℤ => (z:ZMod (q^e))) hy
  have unit_of (z : ℤ) (hz : ¬q ∣ z.natAbs) : IsUnit (z:R) := by
    have h₀ := (ZMod.isUnit_natCast_iff_not_dvd_pow hq he).mpr hz
    have h₁ : IsUnit ((|z|:ℤ):R) := by rwa [←Int.natCast_natAbs, Int.cast_natCast]
    by_cases hz' : 0 ≤ z
    · rwa [abs_of_nonneg hz'] at h₁
    · rw [abs_of_neg (lt_of_not_ge hz'),Int.cast_neg] at h₁
      simpa [R] using h₁.neg
  have chart (t : R) : (↑y*t^2)^2 = descentForm (a:R) c d ((m:R)*t) ((n:R)*t) := by
    unfold descentForm at hr ⊢
    linear_combination t^4*hr
  have inv (z : R) (hz : IsUnit z) : ∃ t : R, z*t=1 := by
    refine ⟨↑hz.unit⁻¹,?_⟩
    calc
      _ = (↑hz.unit:R) * ↑hz.unit⁻¹ := congrArg (fun w : R => w * ↑hz.unit⁻¹) hz.unit_spec.symm
      _ = 1 := by simp
  by_cases hn : q ∣ n.natAbs
  · have hm : ¬q ∣ m.natAbs := by
      intro hm
      exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hm hn)
    obtain ⟨t,ht⟩ := inv (m:R) (unit_of m hm)
    have z := chart t
    rw [ht] at z
    exact h.2 _ _ z
  · obtain ⟨t,ht⟩ := inv (n:R) (unit_of n hn)
    have z := chart t
    rw [ht] at z
    exact h.1 _ _ z

theorem descent_obstructions {m n y : ℤ} (hc : m.natAbs.Coprime n.natAbs) :
    y^2 ≠ descentForm (-337) 10368 2 m n ∧ y^2 ≠ descentForm (-337) 6912 3 m n ∧
    y^2 ≠ descentForm (-337) 3456 6 m n ∧ y^2 ≠ descentForm 674 6125 5 m n :=
  ⟨noProjective (q:=5) (e:=2) (by decide) (by decide) classTwo hc,
    noProjective (q:=3) (e:=4) (by decide) (by decide) classThree hc,
    noProjective (q:=3) (e:=4) (by decide) (by decide) classSix hc,
    noProjective (q:=2) (e:=5) (by decide) (by decide) classFive hc⟩

def plusCount (q : ℕ) [Fintype (ZMod q)] : ℕ :=
  1+((Finset.univ : Finset (ZMod q × ZMod q)).filter
    (fun p => p.2^2=p.1*(p.1-81)*(p.1-256))).card

theorem torsion_reduction_input :
    plusCount 11=8 ∧ plusCount 19=24 ∧
    ¬IsSquare (-81:ℚ) ∧ ¬IsSquare (-175:ℚ) ∧ ¬IsSquare (175:ℚ) ∧
    ¬(11:ℕ) ∣ 2*81*256*175 ∧ ¬(19:ℕ) ∣ 2*81*256*175 := by
  decide +kernel

theorem two_isogeny_input :
    81*256 = (20736:ℤ) ∧ (-337:ℤ)^2-4*20736=30625 ∧
    (-49:ℤ)*(-49+49)*(-49+625)=0^2 ∧
    (175:ℤ)*(175+49)*(175+625)=5600^2 := by decide +kernel

/-- The implication uses the rational-point conclusion of the 2-isogeny
descent. That rank argument is given separately from the Lean kernel audit. -/
theorem slope_exclusion_of_plus_torsion (ht : ∀ x y, eplus x y → y=0)
    {u v p : ℚ} (hu : 0<u) (hv : 0<v) (hp : 0<p) :
    ¬(cubic u (-3/5)=u*p^2 ∧ MagicSquareCornerFiber.quartic u (-3/5)=u*(p*v)^2) := by
  rintro ⟨hc,hq⟩
  obtain ⟨h,hn⟩ := secant_plus_projection hu hv hp hc hq
  exact hn (ht _ _ h)

#print axioms secant_plus_projection
#print axioms elliptic_minus_projection
#print axioms minus_pair_products
#print axioms positive_rank_input
#print axioms orbit_checks
#print axioms short_model
#print axioms descent_obstructions
#print axioms torsion_reduction_input
#print axioms two_isogeny_input
#print axioms slope_exclusion_of_plus_torsion

end MagicSquares.Witness.OneDescent
