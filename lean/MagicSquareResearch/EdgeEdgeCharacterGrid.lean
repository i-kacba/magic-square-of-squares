import MagicSquareResearch.EdgeEdgeCharacter
import MagicSquareResearch.CenterSmallPrimeGrid

/-! Specialization to every full square grid, with both orders of the edges. -/
namespace GlobalQuartet
open MagicSquareCenter

private theorem center_ne_zero {e : ℕ} {a b : ℤ}
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : e≠0 := by
  intro E
  have H := (square 1 1).1
  norm_num [E,grid] at H

/-- All orientations of a phase on an actual opposite pair have rational
half angles. The nonzero center root follows from the board's square entries. -/
theorem grid_rationalHalf {e : ℕ} {a b : ℤ}
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (j : Fin 4) {U : ℂˣ} (p : Projects U ((directions a b j:ℚ)/(e:ℚ)^2)) :
    RationalHalf (U:ℂ) := by
  have en := center_ne_zero square
  have enQ : (e:ℚ)≠0 := by exact_mod_cast en
  obtain ⟨⟨_,u,hu⟩,⟨_,v,hv⟩⟩ := PrimeSlopes.integer_grid_pair square j
  have U : (u:ℚ)^2=(e:ℚ)^2+(directions a b j:ℚ) := by exact_mod_cast hu.symm
  have V : (v:ℚ)^2=(e:ℚ)^2-(directions a b j:ℚ) := by exact_mod_cast hv.symm
  apply rationalHalf_of_pair (r:=(u:ℚ)/e) (s:=(v:ℚ)/e) p
  · rw [div_pow,U,add_div,div_self (pow_ne_zero _ enQ)]
  · rw [div_pow,V,sub_div,div_self (pow_ne_zero _ enQ)]

/-- On every injective centered grid of positive squares, the two edges
and either corner obey no signed three-phase product of ±1. The square
hypotheses supply the half angles for all phases allowed by `Projects`. -/
theorem grid_signed_edge_edge_corner_product {e : ℕ} {a b : ℤ}
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    {z : Fin 4 → ℂˣ} (p : ∀ j, Projects (z j) ((directions a b j:ℚ)/(e:ℚ)^2))
    (swap other : Bool) (sign : Fin 4 → Bool) :
    let i : Fin 4 := if swap then 3 else 2
    let j : Fin 4 := if swap then 2 else 3
    let k : Fin 4 := if other then 1 else 0
    let f (l : Fin 4) := if sign l then z l else (z l)⁻¹
    f i*f j*f k≠1 ∧ f i*f j*f k≠ -1 := by
  have an : a≠0 := by
    intro E
    have eq : grid ((e:ℤ)^2) a b 0 0=grid ((e:ℤ)^2) a b 1 1 := by simp [E,grid]
    exact (by decide : (0:Fin 3)≠1) (distinct eq).1
  have bn : b≠0 := by
    intro E
    have eq : grid ((e:ℤ)^2) a b 0 2=grid ((e:ℤ)^2) a b 1 1 := by simp [E,grid]
    exact (by decide : (0:Fin 3)≠1) (distinct eq).1
  have en := center_ne_zero square
  let den := (e:ℚ)^2
  have den0 : den≠0 := pow_ne_zero 2 (by exact_mod_cast en)
  let A := (a:ℚ)/den
  let B := (b:ℚ)/den
  let c := (directions a b 2:ℚ)/den
  let d := (directions a b 3:ℚ)/den
  have A0 : A≠0 := div_ne_zero (by exact_mod_cast an) den0
  have B0 : B≠0 := div_ne_zero (by exact_mod_cast bn) den0
  have C : c=A+B := by simp [c,A,B,directions,add_div]
  have D : d=A-B := by simp [d,A,B,directions,sub_div]
  have abs_ne : |c|≠|d| := by
    intro e
    rcases abs_eq_abs.mp e with e|e
    · exact B0 (by linarith only [C,D,e])
    · exact A0 (by linarith only [C,D,e])
  let k : Fin 4 := if other then 1 else 0
  have mean : Projects (z k) ((c+(if other then -d else d))/2) := by
    cases other
    · change Projects (z 0) ((c+d)/2)
      rw [show (c+d)/2=A by linarith only [C,D]]
      simpa only [A,den,directions,Matrix.cons_val_zero] using p 0
    · change Projects (z 1) ((c+ -d)/2)
      rw [show (c+ -d)/2=B by linarith only [C,D]]
      simpa [B,den,directions] using p 1
  have mean0 : c+(if other then -d else d)≠0 := by
    cases other
    · intro e; exact A0 (by change c+d=0 at e; linarith only [C,D,e])
    · intro e; exact B0 (by change c+ -d=0 at e; linarith only [C,D,e])
  have result := signed_edge_edge_corner_product other (p 2) (p 3) mean
    (grid_rationalHalf square 2 (p 2)) (grid_rationalHalf square 3 (p 3))
    abs_ne mean0 (sign 2) (sign 3) (sign k)
  let f (l : Fin 4) := if sign l then z l else (z l)⁻¹
  change f 2*f 3*f k≠1 ∧ f 2*f 3*f k≠ -1 at result
  cases swap
  · exact result
  · change f 3*f 2*f k≠1 ∧ f 3*f 2*f k≠ -1
    simpa only [mul_comm (f 2) (f 3)] using result

/-- The same exclusion on an arbitrary full board written in integer entries.
The magic lines and the square at the center provide the centered form. -/
theorem full_grid_signed_edge_edge_corner_product {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2)
    (square : ∀ i j, PositiveSquare (g i j))
    {z : Fin 4 → ℂˣ}
    (p : ∀ j, Projects (z j)
      ((directions (g 0 0-g 1 1) (g 0 2-g 1 1) j:ℚ)/(g 1 1:ℚ)))
    (swap other : Bool) (sign : Fin 4 → Bool) :
    let i : Fin 4 := if swap then 3 else 2
    let j : Fin 4 := if swap then 2 else 3
    let k : Fin 4 := if other then 1 else 0
    let f (l : Fin 4) := if sign l then z l else (z l)⁻¹
    f i*f j*f k≠1 ∧ f i*f j*f k≠ -1 := by
  obtain ⟨_,form⟩ := (lines_iff _ _).mp lines
  obtain ⟨_,e,center⟩ := square 1 1
  let a := g 0 0-g 1 1
  let b := g 0 2-g 1 1
  have H : g=grid ((e:ℤ)^2) a b := by
    change g=grid (g 1 1) a b at form
    rw [←center]
    exact form
  have proj (j : Fin 4) : Projects (z j) ((directions a b j:ℚ)/(e:ℚ)^2) := by
    have P := p j
    change Projects (z j) ((directions a b j:ℚ)/(g 1 1:ℚ)) at P
    rwa [center,Int.cast_pow,Int.cast_natCast] at P
  exact grid_signed_edge_edge_corner_product
    (H ▸ distinct) (H ▸ square) proj swap other sign

#print axioms full_grid_signed_edge_edge_corner_product

#print axioms grid_rationalHalf
#print axioms grid_signed_edge_edge_corner_product
end GlobalQuartet
