import Mathlib

/-! The finite reduction of a physical axis on the congruent-number curve. -/

namespace MagicSquareAxisRankSupersingular

open WeierstrassCurve.Affine

noncomputable section

def curve {K : Type*} [Field K] (D : K) : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, -(D^2), 0⟩

private def cubic {K : Type*} [Field K] (D x : K) := x^3 - D^2*x

private theorem equation {K : Type*} [Field K] (D x y : K) :
    (curve D).Equation x y ↔ y^2 = cubic D x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve, cubic, sub_eq_add_neg]

private theorem elliptic {K : Type*} [Field K] {D : K} (hD : D ≠ 0) (h2 : (2 : K) ≠ 0) :
    (curve D).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have delta : (curve D).Δ = (2 : K)^6 * D^6 := by
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [delta]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hD)

variable {p : ℕ} [Fact p.Prime]

private theorem two_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have prime := Fact.out (p:=p.Prime)
  have lt : 2 < p := by have := prime.two_le; omega
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) lt
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))

/-- Pairing x with −x cancels the character sum, including the three branch fibres. -/
theorem card_points {D : ZMod p} (hD : D ≠ 0) (hp : p % 4 = 3) :
    Nat.card (curve D).Point = p + 1 := by
  classical
  have p2 : p ≠ 2 := by omega
  let _ := elliptic hD (two_ne p2)
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have minus : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp)
  have odd (x : ZMod p) : quadraticChar (ZMod p) (cubic D (-x)) =
      -quadraticChar (ZMod p) (cubic D x) := by
    rw [show cubic D (-x) = -1*cubic D x by unfold cubic; ring, map_mul, minus, neg_one_mul]
  have cancel : ∑ x : ZMod p, quadraticChar (ZMod p) (cubic D x) = 0 := by
    have e := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => quadraticChar (ZMod p) (cubic D x))
    simp only [Equiv.neg_apply, odd, Finset.sum_neg_distrib] at e
    omega
  let roots (x : ZMod p) := {y : ZMod p // y^2 = cubic D x}
  have fibre (x : ZMod p) : (Nat.card (roots x) : ℤ) =
      quadraticChar (ZMod p) (cubic D x) + 1 := by
    have H := quadraticChar_card_sqrts hchar (cubic D x)
    rw [Set.toFinset_card] at H
    rw [Nat.card_eq_fintype_card]
    exact H
  let A := {xy : ZMod p × ZMod p // (curve D).Equation xy.1 xy.2}
  let fibreEquiv : A ≃ Σ x, roots x := (Equiv.subtypeEquivProp (by
    ext xy
    exact equation D xy.1 xy.2)).trans (Equiv.subtypeProdEquivSigmaSubtype _)
  have aff : Nat.card A = p := by
    rw [Nat.card_congr fibreEquiv, Nat.card_sigma]
    zify
    simp_rw [fibre]
    rw [Finset.sum_add_distrib, cancel]
    simp [ZMod.card]
  have e := Nat.card_congr (curve D).pointEquiv
  change Nat.card (curve D).Point = Nat.card (Option A) at e
  rwa [Finite.card_option, aff] at e

abbrev doubling {K : Type*} [Field K] [DecidableEq K] (D : K) := nsmulAddMonoidHom (α := (curve D).Point) 2

private theorem two_mk_eq_zero {K : Type*} [Field K] [DecidableEq K] {D x y : K}
    [IsEll : (curve D).IsElliptic] (h2 : (2 : K) ≠ 0) (h : (curve D).Equation x y) :
    2 • (Point.mk h) = 0 ↔ y = 0 := by
  rw [two_nsmul, ← eq_neg_iff_add_eq_zero]
  change Point.some x y _ = Point.some x ((curve D).negY x y) _ ↔ y = 0
  constructor
  · intro eq
    have Y : y = -y := by simpa [curve, negY] using (Point.some.inj eq).2
    exact (mul_eq_zero.mp (show (2:K)*y=0 by linear_combination Y)).resolve_left h2
  · rintro rfl
    simp [curve, negY]

/-- The doubling kernel has the point at infinity and the three points with y = 0. -/
theorem card_two_torsion {K : Type*} [Field K] [DecidableEq K] {D : K} (hD : D ≠ 0) (h2 : (2:K) ≠ 0) :
    Nat.card (doubling D).ker = 4 := by
  classical
  let _ := elliptic hD h2
  let branches : Finset (K × K) := {(0,0), (D,0), (-D,0)}
  have same (xy : K × K) :
      (∃ h : (curve D).Equation xy.1 xy.2, 2 • Point.mk h = 0) ↔ xy ∈ branches := by
    rcases xy with ⟨x,y⟩
    constructor
    · rintro ⟨h, H⟩
      have yy : y=0 := (two_mk_eq_zero h2 h).mp H
      subst y
      have prod : x*(x-D)*(x+D) = 0 := by
        have E := (equation D x 0).mp h
        unfold cubic at E
        linear_combination -E
      rcases mul_eq_zero.mp prod with prod | z
      · rcases mul_eq_zero.mp prod with z | z
        · simp [branches, z]
        · simp [branches, sub_eq_zero.mp z]
      · simp [branches, eq_neg_of_add_eq_zero_left z]
    · simp only [branches, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩) <;> subst x <;> subst y
      all_goals
        refine ⟨(equation _ _ _).mpr (by unfold cubic; ring), ?_⟩
        exact (two_mk_eq_zero h2 _).mpr rfl
  let E := pointEquivSubtype (W' := curve D) (p := fun P => 2 • P = 0)
    (show 2 • (0 : (curve D).Point)=0 from nsmul_zero ..)
  have cards := Nat.card_congr (E.trans (Equiv.subtypeEquivProp (by ext xy; exact same xy)).optionCongr)
  change Nat.card (doubling D).ker = Nat.card (Option ↥branches) at cards
  rw [cards, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_coe]
  have distinct : D ≠ -D := fun e => (mul_ne_zero h2 hD) (by linear_combination e)
  change branches.card+1=4
  have three : branches.card = 3 := Finset.card_triple_eq_three_iff.mpr (by
    simp [Prod.ext_iff, hD, Ne.symm hD, distinct])
  omega

/-- At every prime p = 3 mod 4 of good reduction the exact group of doubles has (p+1)/4 points. -/
theorem card_doubles {D : ZMod p} (hD : D ≠ 0) (hp : p % 4 = 3) :
    Nat.card (doubling D).range = (p+1)/4 := by
  have C := (doubling D).ker.index_mul_card
  rw [AddSubgroup.index_eq_card, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange _).toEquiv,
    card_two_torsion hD (two_ne (by omega)), card_points hD hp] at C
  omega

theorem doubles_coprime_six {D : ZMod p} (hD : D ≠ 0) (hp : p % 24 = 19) :
    Nat.Coprime 6 (Nat.card (doubling D).range) := by
  rw [card_doubles hD (by omega), show (p+1)/4 = 5+6*(p/24) by omega,
    Nat.coprime_add_mul_left_right]
  decide

/-- A nonzero reduced physical double cannot have order dividing 2, 4, or 6. -/
theorem nonzero_double_not_killed_by_twelve {D : ZMod p} (hD : D ≠ 0) (hp : p % 24 = 19)
    {P : (curve D).Point} (hP : P ∈ (doubling D).range) (finite : P ≠ 0) : 12 • P ≠ 0 := by
  intro H
  have div12 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr H
  have div36 : addOrderOf P ∣ 6^2 := dvd_trans div12 (by decide)
  have order := Nat.eq_one_of_dvd_coprimes ((doubles_coprime_six hD hp).pow_left 2)
    div36 ((doubling D).range.addOrderOf_dvd_natCard hP)
  exact finite (AddMonoid.addOrderOf_eq_one_iff.mp order)

/-- In the supersingular congruence class, a finite double has unit ordinate. -/
theorem affine_double_ordinate_ne_zero {D x y : ZMod p} (hD : D ≠ 0) (hp : p % 24 = 19)
    (h : (curve D).Nonsingular x y) (doubled : Point.some x y h ∈ (doubling D).range) :
    y ≠ 0 := by
  intro hy
  let _ := elliptic hD (two_ne (by omega))
  have killed : (2 : ℕ) • Point.some x y h = 0 := (two_mk_eq_zero (two_ne (by omega)) h.1).mpr hy
  apply nonzero_double_not_killed_by_twelve hD hp doubled (Point.some_ne_zero h)
  rw [show (12 : ℕ) = 6*2 by decide, mul_smul, killed]
  exact nsmul_zero ..

#print axioms card_points
#print axioms card_two_torsion
#print axioms card_doubles
#print axioms doubles_coprime_six
#print axioms nonzero_double_not_killed_by_twelve
#print axioms affine_double_ordinate_ne_zero

end
end MagicSquareAxisRankSupersingular
