import MagicSquareResearch.RationalCornerTests

/-! Parametrization and symmetry checks for equal-squareclass leg ratios. -/

namespace MagicSquares.Witness.SlopePairs
open MagicSquareCircleAxis MagicSquareRationalParameters

def middle (x y : ℚ) : ℚ := (x^2+1)*(y^2+1)
def offsetA (x y : ℚ) : ℚ := 2*y*(x^2-1)
def offsetB (x y : ℚ) : ℚ := 2*x*(y^2-1)

theorem generated_pair {d a b : ℚ} (h : a≠b) :
    let x := d*a*b
    let y := (a+b)/(a-b)
    middle x y+offsetA x y=(2*b/(a-b))^2*(1+(d*a^2)^2) ∧
    middle x y-offsetA x y=(2*a/(a-b))^2*(1+(d*b^2)^2) := by
  dsimp [middle,offsetA]
  constructor <;> field_simp [sub_ne_zero.mpr h] <;> ring

theorem recover_slopes {d a b : ℚ} (h : a≠b) (ha : a≠0) (hb : b≠0) :
    let x := d*a*b
    let y := (a+b)/(a-b)
    x*(y+1)/(y-1)=d*a^2 ∧ x*(y-1)/(y+1)=d*b^2 := by
  have hn := sub_ne_zero.mpr h
  have ep : (a+b)/(a-b)+1=2*a/(a-b) := by
    field_simp [hn]
    ring
  have em : (a+b)/(a-b)-1=2*b/(a-b) := by
    field_simp [hn]
    ring
  dsimp only
  rw [ep,em]
  constructor <;> field_simp [ha,hb,hn]

theorem automatic_A {d a b : ℚ} (h : a≠b)
    (hp : IsSquare (1+(d*a^2)^2)) (hq : IsSquare (1+(d*b^2)^2)) :
    Pair (middle (d*a*b) ((a+b)/(a-b))) (offsetA (d*a*b) ((a+b)/(a-b))) := by
  obtain ⟨ep,em⟩ := generated_pair (d:=d) h
  unfold Pair
  rw [ep,em]
  exact ⟨(show IsSquare ((2*b/(a-b))^2) from ⟨_,pow_two _⟩).mul hp,
    (show IsSquare ((2*a/(a-b))^2) from ⟨_,pow_two _⟩).mul hq⟩

theorem inversion_x {x y : ℚ} (hx : x≠0) :
    middle x⁻¹ y=x⁻¹^2*middle x y ∧
    offsetA x⁻¹ y=-(x⁻¹^2*offsetA x y) ∧
    offsetB x⁻¹ y=x⁻¹^2*offsetB x y := by
  unfold middle offsetA offsetB
  refine ⟨?_,?_,?_⟩ <;> field_simp [hx] <;> ring

theorem inversion_y {x y : ℚ} (hy : y≠0) :
    middle x y⁻¹=y⁻¹^2*middle x y ∧
    offsetA x y⁻¹=y⁻¹^2*offsetA x y ∧
    offsetB x y⁻¹=-(y⁻¹^2*offsetB x y) := by
  unfold middle offsetA offsetB
  refine ⟨?_,?_,?_⟩ <;> field_simp [hy] <;> ring

theorem square_tests_from_slopes {d a b : ℚ} (h : a≠b)
    (hp : IsSquare (1+(d*a^2)^2)) (hq : IsSquare (1+(d*b^2)^2)) :
    let x := d*a*b
    let y := (a+b)/(a-b)
    let M := middle x y
    let A := offsetA x y
    let B := offsetB x y
    Tests M A B ↔ A≠0 ∧ B≠0 ∧ IsSquare M ∧ Pair M B := by
  dsimp only
  unfold Tests
  have hA := automatic_A h hp hq
  tauto

theorem normalized_pair_is_generated {x y : ℚ} (hx : 1<x) (hy : 1<y)
    (hp : Pair (middle x y) (offsetA x y)) :
    ∃ d a : ℚ, 0<d ∧ 1<a ∧ x=d*a ∧ y=(a+1)/(a-1) ∧
      IsSquare (1+(d*a^2)^2) ∧ IsSquare (1+d^2) := by
  let a := (y+1)/(y-1)
  have hden := sub_pos.mpr hy
  have ha : 1<a := (lt_div_iff₀ hden).mpr (by linarith)
  have ha0 : a≠0 := ne_of_gt (by linarith)
  have ha1 : a-1≠0 := sub_ne_zero.mpr ha.ne'
  let d := x/a
  have hd : 0<d := div_pos (by linarith) (by linarith)
  have ex : x=d*a := (div_mul_cancel₀ _ ha0).symm
  have ey : y=(a+1)/(a-1) := by
    symm
    apply (div_eq_iff ha1).mpr
    dsimp [a]
    field_simp [hden.ne']
    ring
  obtain ⟨ep,em⟩ := generated_pair (d:=d) (a:=a) (b:=1) ha.ne'
  simp only [mul_one,one_pow] at ep em
  rw [←ex,←ey] at ep em
  have mul_square {k t : ℚ} (hk : k≠0) (hs : IsSquare (k^2*t)) : IsSquare t := by
    have sq := hs.div (show IsSquare (k^2) from ⟨k,pow_two _⟩)
    simpa [hk] using sq
  refine ⟨d,a,hd,ha,ex,ey,?_,?_⟩
  · apply mul_square (div_ne_zero (by norm_num : (2:ℚ)≠0) ha1)
    exact ep ▸ hp.1
  · apply mul_square (div_ne_zero (mul_ne_zero (by norm_num : (2:ℚ)≠0) ha0) ha1)
    exact em ▸ hp.2

theorem control :
    let d : ℚ := 3
    let a : ℚ := 20/7
    let b : ℚ := 2/3
    let p := d*a^2
    let q := d*b^2
    let x := d*a*b
    let y := (a+b)/(a-b)
    let M := (7*23)^2*middle x y
    let A := (7*23)^2*offsetA x y
    let B := (7*23)^2*offsetB x y
    p=1200/49 ∧ q=4/3 ∧ 1+p^2=(1201/49)^2 ∧ 1+q^2=(5/3)^2 ∧
    x=40/7 ∧ y=37/23 ∧ M=3129802 ∧ A=2639802 ∧ B=470400 ∧
    0<B ∧ 2*B<A ∧ A+B<M ∧
    M+A=2402^2 ∧ M-A=700^2 ∧
    M-A-B=140^2 ∧ M+A+B=2498^2 ∧ M+A-B=2302^2 ∧ M-A+B=980^2 ∧
    ¬ IsSquare M ∧ ¬ IsSquare (M+B) ∧ ¬ IsSquare (M-B) := by
  unfold middle offsetA offsetB
  decide +kernel

#print axioms generated_pair
#print axioms recover_slopes
#print axioms automatic_A
#print axioms inversion_x
#print axioms inversion_y
#print axioms square_tests_from_slopes
#print axioms normalized_pair_is_generated
#print axioms control

end MagicSquares.Witness.SlopePairs
