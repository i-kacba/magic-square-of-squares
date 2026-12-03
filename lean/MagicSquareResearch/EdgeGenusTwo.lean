import MagicSquareResearch.EdgeCoupledQuartics

/-! The six genus-two quotients of the coupled fourth-power cover. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeGenusTwo

structure QuotientModel where
  numerator : Fin 4
  denominator : Fin 4
  firstRoot : Fin 4
  secondRoot : Fin 4
  twist : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  seedY : ℤ

/-- The order is (R,S/2), (R,U/2), (R,1), (S/2,U/2), (S/2,1), (U/2,1). -/
def models : Fin 6 → QuotientModel :=
  ![⟨0,1,2,3,3,-20,21,-77,80,3⟩,
    ⟨0,2,1,3,3,20,1,-17,80,63⟩,
    ⟨0,3,1,2,1,77,3,17,63,80⟩,
    ⟨1,2,0,3,3,21,-1,-17,77,60⟩,
    ⟨1,3,0,2,1,80,-3,17,60,77⟩,
    ⟨2,3,0,1,1,80,-63,77,-60,17⟩]

def quintic {K : Type*} [CommRing K] (m : QuotientModel) (X : K) : K :=
  (m.twist : K)*X*((m.a : K)*X^2+m.b)*((m.c : K)*X^2+m.d)

def roots (R S U : ℚ) : Fin 4 → ℚ := ![R,S/2,U/2,1]

def quotientX (m : QuotientModel) (z : Fin 4 → ℚ) : ℚ :=
  (z m.numerator / z m.denominator)^2

def quotientY (m : QuotientModel) (z : Fin 4 → ℚ) : ℚ :=
  (m.seedY : ℚ)*(z m.numerator/z m.denominator)*
    (z m.firstRoot/z m.denominator)^2*(z m.secondRoot/z m.denominator)^2

private theorem normalized_fourths {R S U : ℚ} (h : CoupledQuartics R S U) :
    (S/2)^4 = (77*R^4+3)/80 ∧ (U/2)^4 = (17*R^4+63)/80 := by
  constructor
  · linear_combination -h.1/80
  · linear_combination -h.2/80

private theorem model_linear_forms {R S U : ℚ} (h : CoupledQuartics R S U) (i : Fin 6) :
    let m := models i
    let z := roots R S U
    (m.a : ℚ)*(z m.numerator)^4 + (m.b : ℚ)*(z m.denominator)^4 =
      ((m.a : ℚ)+m.b)*(z m.firstRoot)^4 ∧
    (m.c : ℚ)*(z m.numerator)^4 + (m.d : ℚ)*(z m.denominator)^4 =
      ((m.c : ℚ)+m.d)*(z m.secondRoot)^4 := by
  obtain ⟨eqS,eqU⟩ := normalized_fourths h
  fin_cases i
  · change ((-20:ℤ):ℚ)*R^4+((21:ℤ):ℚ)*(S/2)^4 =
       (((-20:ℤ):ℚ)+((21:ℤ):ℚ))*(U/2)^4 ∧
     ((-77:ℤ):ℚ)*R^4+((80:ℤ):ℚ)*(S/2)^4 =
       (((-77:ℤ):ℚ)+((80:ℤ):ℚ))*(1:ℚ)^4
    constructor <;> simp only [eqS,eqU] <;> ring
  · change ((20:ℤ):ℚ)*R^4+((1:ℤ):ℚ)*(U/2)^4 =
       (((20:ℤ):ℚ)+((1:ℤ):ℚ))*(S/2)^4 ∧
     ((-17:ℤ):ℚ)*R^4+((80:ℤ):ℚ)*(U/2)^4 =
       (((-17:ℤ):ℚ)+((80:ℤ):ℚ))*(1:ℚ)^4
    constructor <;> simp only [eqS,eqU] <;> ring
  · change ((77:ℤ):ℚ)*R^4+((3:ℤ):ℚ)*(1:ℚ)^4 =
       (((77:ℤ):ℚ)+((3:ℤ):ℚ))*(S/2)^4 ∧
     ((17:ℤ):ℚ)*R^4+((63:ℤ):ℚ)*(1:ℚ)^4 =
       (((17:ℤ):ℚ)+((63:ℤ):ℚ))*(U/2)^4
    constructor <;> simp only [eqS,eqU] <;> ring
  · change ((21:ℤ):ℚ)*(S/2)^4+((-1:ℤ):ℚ)*(U/2)^4 =
       (((21:ℤ):ℚ)+((-1:ℤ):ℚ))*R^4 ∧
     ((-17:ℤ):ℚ)*(S/2)^4+((77:ℤ):ℚ)*(U/2)^4 =
       (((-17:ℤ):ℚ)+((77:ℤ):ℚ))*(1:ℚ)^4
    constructor <;> simp only [eqS,eqU] <;> ring
  · change ((80:ℤ):ℚ)*(S/2)^4+((-3:ℤ):ℚ)*(1:ℚ)^4 =
       (((80:ℤ):ℚ)+((-3:ℤ):ℚ))*R^4 ∧
     ((17:ℤ):ℚ)*(S/2)^4+((60:ℤ):ℚ)*(1:ℚ)^4 =
       (((17:ℤ):ℚ)+((60:ℤ):ℚ))*(U/2)^4
    constructor <;> simp only [eqS,eqU] <;> ring
  · change ((80:ℤ):ℚ)*(U/2)^4+((-63:ℤ):ℚ)*(1:ℚ)^4 =
       (((80:ℤ):ℚ)+((-63:ℤ):ℚ))*R^4 ∧
     ((77:ℤ):ℚ)*(U/2)^4+((-60:ℤ):ℚ)*(1:ℚ)^4 =
       (((77:ℤ):ℚ)+((-60:ℤ):ℚ))*(S/2)^4
    constructor <;> simp only [eqS,eqU] <;> ring

theorem model_constants : ∀ i : Fin 6, let m := models i
    m.seedY^2 = m.twist*(m.a+m.b)*(m.c+m.d) ∧
    2*m.twist*m.a*m.b*m.c*m.d*(m.a*m.d-m.b*m.c) ≠ 0 := by
  decide +kernel

theorem collision_images : ∀ i : Fin 6, let m := models i
    quotientX m (roots 1 2 2) = 1 ∧ quotientY m (roots 1 2 2) = (m.seedY : ℚ) ∧
      (m.seedY : ℚ)^2 = quintic m (1 : ℚ) := by
  decide +kernel

private theorem roots_nonzero {R S U : ℚ} (h : CoupledQuartics R S U) (i : Fin 4) :
    roots R S U i ≠ 0 := by
  have hr := coupled_nonzero_r h
  have hs : S ≠ 0 := by
    intro hz
    have e := h.1
    rw [hz] at e
    nlinarith [sq_nonneg (R^2)]
  have hu : U ≠ 0 := by
    intro hz
    have e := h.2
    rw [hz] at e
    nlinarith [sq_nonneg (R^2)]
  fin_cases i
  · exact hr
  · exact div_ne_zero hs (by norm_num)
  · exact div_ne_zero hu (by norm_num)
  · exact one_ne_zero

theorem maps_to_genus_two {R S U : ℚ} (h : CoupledQuartics R S U) (i : Fin 6) :
    let m := models i
    let z := roots R S U
    (quotientY m z)^2 = quintic m (quotientX m z) ∧ 0 < quotientX m z := by
  dsimp only
  let m := models i
  let z := roots R S U
  have hj : z m.denominator ≠ 0 := roots_nonzero h _
  have hn : z m.numerator ≠ 0 := roots_nonzero h _
  obtain ⟨e0,e1⟩ := model_linear_forms h i
  have h0 : (m.a : ℚ)*(quotientX m z)^2+m.b =
      ((m.a : ℚ)+m.b)*(z m.firstRoot/z m.denominator)^4 := by
    unfold quotientX
    field_simp [hj]
    rw [mul_comm ((z m.denominator)^4) (m.b : ℚ)]
    exact e0
  have h1 : (m.c : ℚ)*(quotientX m z)^2+m.d =
      ((m.c : ℚ)+m.d)*(z m.secondRoot/z m.denominator)^4 := by
    unfold quotientX
    field_simp [hj]
    rw [mul_comm ((z m.denominator)^4) (m.d : ℚ)]
    exact e1
  have hy : (m.seedY : ℚ)^2 = (m.twist : ℚ)*((m.a : ℚ)+m.b)*((m.c : ℚ)+m.d) := by
    exact_mod_cast (model_constants i).1
  change (quotientY m z)^2 = quintic m (quotientX m z) ∧ 0 < quotientX m z
  constructor
  · unfold quintic quotientY
    rw [h0,h1]
    unfold quotientX
    linear_combination (z m.numerator/z m.denominator)^2*
      (z m.firstRoot/z m.denominator)^4*(z m.secondRoot/z m.denominator)^4*hy
  · exact sq_pos_of_ne_zero (div_ne_zero hn hj)

private theorem fourth_ratio_one {a b : ℚ} (hb : b ≠ 0) :
    (a/b)^2=1 ↔ a^4=b^4 := by
  constructor
  · intro h
    have e : (a/b)^4 = 1 := by rw [show (a/b)^4 = ((a/b)^2)^2 by ring,h,one_pow]
    rw [div_pow] at e
    exact (div_eq_iff (pow_ne_zero _ hb)).mp e |>.trans (one_mul _)
  · intro h
    have eq : ((a/b)^2-1)*((a/b)^2+1)=0 := by
      have e : (a/b)^4=1 := by rw [div_pow,h,div_self (pow_ne_zero _ hb)]
      linear_combination e
    rcases mul_eq_zero.mp eq with he | he
    · exact sub_eq_zero.mp he
    · nlinarith [sq_nonneg (a/b)]

/-- On every quotient the value X=1 is exactly the collision fiber of the
coupled cover, independent of all choices of signs of the original roots. -/
theorem quotient_abscissa_one {R S U : ℚ} (h : CoupledQuartics R S U) (i : Fin 6) :
    quotientX (models i) (roots R S U) = 1 ↔ R^4 = 1 := by
  rw [quotientX,fourth_ratio_one (roots_nonzero h _)]
  obtain ⟨eqS,eqU⟩ := normalized_fourths h
  fin_cases i
  · change R^4=(S/2)^4 ↔ R^4=1
    simp only [eqS]
    constructor <;> intro e <;> linarith
  · change R^4=(U/2)^4 ↔ R^4=1
    simp only [eqU]
    constructor <;> intro e <;> linarith
  · change R^4=(1:ℚ)^4 ↔ R^4=1
    simp only [one_pow]
  · change (S/2)^4=(U/2)^4 ↔ R^4=1
    simp only [eqS,eqU]
    constructor <;> intro e <;> linarith
  · change (S/2)^4=(1:ℚ)^4 ↔ R^4=1
    simp only [eqS,one_pow]
    constructor <;> intro e <;> linarith
  · change (U/2)^4=(1:ℚ)^4 ↔ R^4=1
    simp only [eqU,one_pow]
    constructor <;> intro e <;> linarith

/-- A rational-point classification on just one of these quotients suffices
if it restricts only positive square abscissae. -/
theorem edge_collision_of_quotient_statement (i : Fin 6)
    (bound : ∀ X Y : ℚ, 0 < X → IsSquare X → Y^2 = quintic (models i) X → X = 1)
    {v : ℚ} (hl : -25 < v) (hu : v < 25) (hs : SmoothEdge.SixSquares v) : v^2 = 576 := by
  obtain ⟨R,S,U,t,y,_,_,eS,eU,h⟩ := edge_coupled_quartics hl hu hs
  have hq : CoupledQuartics R S U := ⟨eS,eU⟩
  obtain ⟨he,hpos⟩ := maps_to_genus_two hq i
  have h1 := bound _ _ hpos ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩) he
  exact h.mp ((quotient_abscissa_one hq i).mp h1)

/-- Each of the two quadratic branch factors is irreducible over ℚ. -/
theorem quadratic_branches_nonsplit : ∀ i : Fin 6, let m := models i
    ¬ IsSquare (-(m.b : ℚ)/m.a) ∧ ¬ IsSquare (-(m.d : ℚ)/m.c) := by
  decide +kernel

#print axioms quadratic_branches_nonsplit
#print axioms model_constants
#print axioms collision_images
#print axioms maps_to_genus_two
#print axioms edge_collision_of_quotient_statement

end MagicSquares.Witness.EdgeSieve.EdgeGenusTwo
