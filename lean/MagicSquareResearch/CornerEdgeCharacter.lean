import MagicSquareResearch.GlobalQuartetBlocks

/-! The two corners and either edge cannot have a signed three-phase product of ±1. -/
namespace GlobalQuartet

private theorem unit_sum_impossible {x y a b : ℚ} (ha : a≠0) (hb : b≠0)
    (hc : a+b≠0) (hx : x^2+a^2=1) (hy : y^2+b^2=1) :
    x*b+a*y ≠ a+b := by
  intro E
  let t := (1-x)/a
  have U : t*a=1-x := by dsimp [t]; field_simp
  have V : t*b=y-1 := by
    apply mul_right_cancel₀ ha
    calc t*b*a = t*a*b := by ring
         _ = (1-x)*b := by rw [U]
         _ = (y-1)*a := by linarith
  have X : x=1-t*a := by linarith
  have Y : y=1+t*b := by linarith
  rw [X] at hx
  rw [Y] at hy
  have A : a*(a*(1+t^2)-2*t)=0 := by linarith only [hx]
  have B : b*(b*(1+t^2)+2*t)=0 := by linarith only [hy]
  have H := (mul_eq_zero.mp A).resolve_left ha
  have J := (mul_eq_zero.mp B).resolve_left hb
  have Z : (a+b)*(1+t^2)=0 := by linarith only [H,J]
  exact ((mul_ne_zero hc (by positivity)) Z)

private theorem abs_project_im {z : ℂˣ} {a : ℚ} (h : Projects z a) :
    |(z:ℂ).im| = (|a|:ℚ) := by
  obtain ⟨x,_,H|H⟩ := h <;> simp [H,phase_im]

private theorem neg_offset {z : ℂˣ} {a : ℚ} (p : Projects z a) : Projects z (-a) := by
  obtain ⟨x,H,P⟩ := p
  have E : phase (-x) (-a) = -phase x a := by
    simp [phase]; ring
  exact ⟨-x,by simpa using H,by simpa [E,or_comm] using P⟩

theorem product_cannot_project_sum {U V : ℂˣ} {a b : ℚ}
    (hu : Projects U a) (hv : Projects V b) (ha : a≠0) (hb : b≠0) (hc : a+b≠0) :
    ¬Projects (U*V) (a+b) := by
  intro H
  have P := abs_project_im H
  obtain ⟨x,X,hu⟩ := hu
  obtain ⟨y,Y,hv⟩ := hv
  have I : ((phase x a)*(phase y b)).im = ((x*b+a*y:ℚ):ℝ) := by
    simp [Complex.mul_im,phase_re,phase_im]
  have AB : |x*b+a*y|=|a+b| := by
    rcases hu with hu|hu <;> rcases hv with hv|hv <;>
      simp only [Units.val_mul,hu,hv,neg_mul,mul_neg,neg_neg,Complex.neg_im,abs_neg,I,
        ←Rat.cast_abs] at P <;> exact_mod_cast P
  rcases abs_eq_abs.mp AB with h|h
  · exact unit_sum_impossible ha hb hc X Y h
  · exact unit_sum_impossible (x := -x) (y := -y) ha hb hc (by simpa using X)
      (by simpa using Y) (by linarith)

private theorem signed_oriented_projects {z : ℂˣ} {a : ℚ} (h : Projects z a) (s : Bool) :
    Projects (if s then z else z⁻¹) a := by
  cases s <;> first | exact h | exact inverse_projects h

/-- All independent exponent signs on the two corners and either edge. -/
theorem signed_corner_edge_product {A B C : ℂˣ} {a b : ℚ} (minus : Bool)
    (hA : Projects A a) (hB : Projects B b)
    (hC : Projects C (a + (if minus then -b else b)))
    (ha : a≠0) (hb : b≠0) (hc : a + (if minus then -b else b)≠0)
    (sa sb sc : Bool) :
    let U := if sa then A else A⁻¹
    let V := if sb then B else B⁻¹
    let W := if sc then C else C⁻¹
    U*V*W ≠ 1 ∧ U*V*W ≠ -1 := by
  dsimp only
  let U := if sa then A else A⁻¹
  let V := if sb then B else B⁻¹
  let W := if sc then C else C⁻¹
  let b' := if minus then -b else b
  have BB : Projects V b' := by
    have H := signed_oriented_projects hB sb
    cases minus <;> first | exact H | exact neg_offset H
  have bn : b'≠0 := by cases minus <;> simp [b',hb]
  have bad := product_cannot_project_sum (signed_oriented_projects hA sa) BB ha bn hc
  have P : Projects W⁻¹ (a+b') := inverse_projects (signed_oriented_projects hC sc)
  change U*V*W≠1 ∧ U*V*W≠ -1
  constructor
  · intro E
    have K : U*V=W⁻¹ := by calc
      U*V = (U*V*W)*W⁻¹ := by group
      _ = W⁻¹ := by rw [E,one_mul]
    exact bad (K ▸ P)
  · intro E
    have K : U*V= -W⁻¹ := by calc
      U*V = (U*V*W)*W⁻¹ := by group
      _ = -W⁻¹ := by rw [E,neg_one_mul]
    exact bad (K ▸ negative_projects P)

#print axioms product_cannot_project_sum
#print axioms signed_corner_edge_product
end GlobalQuartet
