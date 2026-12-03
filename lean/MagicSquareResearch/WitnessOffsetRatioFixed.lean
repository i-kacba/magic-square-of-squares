import MagicSquareResearch.WitnessOffsetRatio
import Mathlib.Data.ZMod.Units

/-! Fixed-offset descent data and the exact reduction to the elliptic curve. -/

namespace MagicSquares.Witness.OffsetRatio

private def a0 : ℤ := -42961
private def b0 : ℤ := 120^2*169^2
private def a1 : ℤ := -2*a0
private def b1 : ℤ := a0^2-4*b0

private def primes0 (i : Fin 7) : ℕ := ![3,7,7,3,3,17,3] i
private def exp0 (i : Fin 7) : ℕ := ![2,1,1,2,2,1,2] i
private def classes0 (i : Fin 7) : ℤ := ![3,5,13,15,39,65,195] i
private def primes1 (i : Fin 3) : ℕ := ![5,5,13] i
private def classes1 (i : Fin 3) : ℤ := ![7,17,119] i

def form {R : Type} [CommRing R] (a b d m n : R) : R := d*m^4+a*m^2*n^2+b*n^4

private def NoChart (N : ℕ) (a b d : ℤ) : Prop :=
  (∀ x y : ZMod N, y^2 ≠ form (a:ZMod N) b d x 1) ∧
    (∀ x y : ZMod N, y^2 ≠ form (a:ZMod N) b d 1 x)

private theorem base_charts : ∀ i : Fin 7, NoChart (primes0 i ^ exp0 i) a0 (b0/classes0 i) (classes0 i) := by
  intro i
  fin_cases i
  · change NoChart 9 a0 (b0/3) 3
    unfold NoChart
    decide +kernel
  · change NoChart 7 a0 (b0/5) 5
    unfold NoChart
    decide +kernel
  · change NoChart 7 a0 (b0/13) 13
    unfold NoChart
    decide +kernel
  · change NoChart 9 a0 (b0/15) 15
    unfold NoChart
    decide +kernel
  · change NoChart 9 a0 (b0/39) 39
    unfold NoChart
    decide +kernel
  · change NoChart 17 a0 (b0/65) 65
    unfold NoChart
    decide +kernel
  · change NoChart 9 a0 (b0/195) 195
    unfold NoChart
    decide +kernel

private theorem dual_charts : ∀ i : Fin 3, NoChart (primes1 i ^ 1) a1 (b1/classes1 i) (classes1 i) := by
  intro i
  fin_cases i
  · change NoChart 5 a1 (b1/7) 7
    unfold NoChart
    decide +kernel
  · change NoChart 5 a1 (b1/17) 17
    unfold NoChart
    decide +kernel
  · change NoChart 13 a1 (b1/119) 119
    unfold NoChart
    decide +kernel

private theorem noProjective {q e : ℕ} (hq : q.Prime) (he : 0<e) {a b d : ℤ}
    (h : NoChart (q^e) a b d) {m n y : ℤ} (hc : m.natAbs.Coprime n.natAbs) :
    y^2 ≠ form a b d m n := by
  intro hy
  let R := ZMod (q^e)
  have hr : (y:R)^2 = form (a:R) b d (m:R) n := by
    simpa [R,form] using congrArg (fun z : ℤ => (z:ZMod (q^e))) hy
  have unit_of (z : ℤ) (hz : ¬q ∣ z.natAbs) : IsUnit (z:R) := by
    have h₀ := (ZMod.isUnit_natCast_iff_not_dvd_pow hq he).mpr hz
    have h₁ : IsUnit ((|z|:ℤ):R) := by rwa [←Int.natCast_natAbs, Int.cast_natCast]
    by_cases hz' : 0 ≤ z
    · rwa [abs_of_nonneg hz'] at h₁
    · rw [abs_of_neg (lt_of_not_ge hz'),Int.cast_neg] at h₁
      simpa [R] using h₁.neg
  have chart (t : R) : (↑y*t^2)^2 = form (a:R) b d ((m:R)*t) ((n:R)*t) := by
    unfold form at hr ⊢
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

theorem descent_base {m n y : ℤ} (hc : m.natAbs.Coprime n.natAbs) (i : Fin 7) :
    y^2 ≠ form a0 (b0/classes0 i) (classes0 i) m n :=
  noProjective ((by decide +kernel : ∀ i : Fin 7, (primes0 i).Prime) i)
    ((by decide +kernel : ∀ i : Fin 7, 0<exp0 i) i) (base_charts i) hc

theorem descent_dual {m n y : ℤ} (hc : m.natAbs.Coprime n.natAbs) (i : Fin 3) :
    y^2 ≠ form a1 (b1/classes1 i) (classes1 i) m n :=
  noProjective ((by decide +kernel : ∀ i : Fin 3, (primes1 i).Prime) i) (by decide) (dual_charts i) hc

def fixedE (X Y : ℚ) : Prop := Y^2=X*(X-14400)*(X-28561)
private def count (p : ℕ) [Fintype (ZMod p)] : ℕ :=
  1+((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun q => q.2^2=q.1*(q.1-14400)*(q.1-28561))).card

theorem class_and_torsion_input :
    (85922:ℤ)=a1 ∧ b1=2401*83521 ∧
    fixedE 48672 (169*119*288) ∧ fixedE 8450 (169*119*50) ∧
    (48672:ℤ)=2*156^2 ∧ ¬ IsSquare (8450:ℚ) ∧
    count 11=8 ∧ count 19=24 ∧
    ¬(11:ℕ) ∣ 2*120*169*119 ∧ ¬(19:ℕ) ∣ 2*120*169*119 := by
  unfold fixedE
  decide +kernel

theorem fixed_curve_of_ratio {u y : ℚ} (hu : 0<u) (hz : u < 120/169)
    (h₁ : IsSquare (1+u)) (h₂ : IsSquare (1-u))
    (hy : (u/(120/169))^2+y^2=1) :
    ∃ X Y : ℚ, 0<X ∧ X<14400 ∧ IsSquare X ∧ fixedE X Y := by
  obtain ⟨p,hp⟩ := (h₁.mul h₂).exists_sq
  have hs : p^2=1-u^2 := by linear_combination -hp
  let q := (120/169)*y
  have hq : q^2=(120/169)^2-u^2 := by
    dsimp [q]
    linear_combination (120/169 : ℚ)^2*hy
  refine ⟨(169*u)^2,169^3*u*p*q,by positivity,?_,⟨169*u,pow_two _⟩,?_⟩
  · have hl : 169*u<120 := by linarith
    have hh := (sq_lt_sq₀ (by positivity : 0≤169*u) (by norm_num : (0:ℚ)≤120)).mpr hl
    norm_num at hh
    exact hh
  · unfold fixedE
    simp only [mul_pow]
    rw [hs,hq]
    ring

theorem no_fixed_lift_of_torsion_list
    (h : ∀ X Y, fixedE X Y → X=0 ∨ X=14400 ∨ X=28561 ∨ X=8450 ∨ X=48672)
    {u y : ℚ} (hu : 0<u) (hz : u<120/169)
    (h₁ : IsSquare (1+u)) (h₂ : IsSquare (1-u)) : (u/(120/169))^2+y^2 ≠ 1 := by
  intro he
  obtain ⟨X,Y,xp,xl,xs,hxy⟩ := fixed_curve_of_ratio hu hz h₁ h₂ he
  have b : X=8450 := by rcases h X Y hxy with e|e|e|e|e <;> linarith
  rw [b] at xs
  exact class_and_torsion_input.2.2.2.2.2.1 xs

theorem square_denominator_is_insufficient :
    let u : ℚ := 840/1369
    let z : ℚ := 120/169
    let x := u/z
    0<u ∧ u<z ∧ 1+u=(47/37)^2 ∧ 1-u=(23/37)^2 ∧
      1+z=(17/13)^2 ∧ 1-z=(7/13)^2 ∧
      x=1183/1369 ∧ x.den=37^2 ∧ x.num%2=1 ∧
      1-x^2=474672/1874161 ∧ ¬IsSquare (1-x^2) := by decide +kernel

#print axioms descent_base
#print axioms descent_dual
#print axioms class_and_torsion_input
#print axioms fixed_curve_of_ratio
#print axioms no_fixed_lift_of_torsion_list
#print axioms square_denominator_is_insufficient

end MagicSquares.Witness.OffsetRatio
