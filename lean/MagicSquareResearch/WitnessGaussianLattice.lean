
import MagicSquareResearch.WitnessRotation
import MagicSquareResearch.Center

/-! Gaussian products of normalized opposite square pairs. -/

namespace MagicSquares.Witness.GaussianLattice

open MagicSquareCenter (grid Lines grid_lines)
open MagicSquareCenter.Rotation (Point normSq)
open MagicSquares.Witness.Rotation (gaussianMul normSq_gaussianMul SquarePhase
  square_phase_imag_pairs)

def ofRoots (lo hi e : ℚ) : Point := ((hi+lo)/(2*e),(hi-lo)/(2*e))

theorem ofRoots_norm (lo hi e : ℚ) (he : e ≠ 0) (h : lo^2+hi^2=2*e^2) :
    normSq (ofRoots lo hi e) = 1 := by
  change ((hi+lo)/(2*e))^2+((hi-lo)/(2*e))^2=1
  rw [div_pow, div_pow, ← add_div]
  apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) he))).2
  linear_combination 2*h

def offset (u : Point) : ℚ := |(gaussianMul u u).2|

theorem offset_squares (u : Point) (hu : normSq u=1) :
    IsSquare (1-offset u) ∧ IsSquare (1+offset u) := by
  have hh : IsSquare (1-(gaussianMul u u).2) ∧ IsSquare (1+(gaussianMul u u).2) :=
    (square_phase_imag_pairs _).mp ⟨_,⟨u,hu,rfl⟩,rfl⟩
  unfold offset
  by_cases hs : 0 ≤ (gaussianMul u u).2
  · simpa only [abs_of_nonneg hs] using hh
  · rw [abs_of_neg (lt_of_not_ge hs), sub_neg_eq_add]
    simpa only [sub_eq_add_neg] using hh.symm

def generator : Fin 4 → Point :=
  ![ofRoots 289 527 425, ofRoots 235 395 325, ofRoots 32335 41615 37265,
    ofRoots 23768880497 274066455271 194521697485]

theorem generator_values :
    generator 0 = (24/25,7/25) ∧ generator 1 = (63/65,16/65) ∧
    generator 2 = (255/257,32/257) ∧
    generator 3 = (148917667884/194521697485,125148787387/194521697485) := by
  decide +kernel

theorem generator_norm : ∀ i, normSq (generator i)=1 := by
  decide +kernel

def powNat : ℕ → Point → Point
  | 0, _ => (1,0)
  | n+1, u => gaussianMul (powNat n u) u

def phasePow (u : Point) (n : ℤ) : Point :=
  if n<0 then powNat n.natAbs (u.1,-u.2) else powNat n.natAbs u

private theorem powNat_norm (u : Point) (h : normSq u=1) (n : ℕ) :
    normSq (powNat n u)=1 := by
  induction n with
  | zero => norm_num [powNat, normSq]
  | succ n ih => rw [powNat,normSq_gaussianMul,ih,h,mul_one]

private theorem phasePow_norm (u : Point) (h : normSq u=1) (n : ℤ) :
    normSq (phasePow u n)=1 := by
  unfold phasePow
  split
  · apply powNat_norm
    simpa [normSq] using h
  · exact powNat_norm u h _

def lattice (n : Fin 4 → ℤ) : Point :=
  gaussianMul (gaussianMul (phasePow (generator 0) (n 0)) (phasePow (generator 1) (n 1)))
    (gaussianMul (phasePow (generator 2) (n 2)) (phasePow (generator 3) (n 3)))

def box (b : ℕ) (n : Fin 4 → ℤ) : Prop := ∀ j, (n j).natAbs ≤ b

theorem lattice_squares (n : Fin 4 → ℤ) :
    IsSquare (1-offset (lattice n)) ∧ IsSquare (1+offset (lattice n)) := by
  apply offset_squares
  have h (i : Fin 4) (k : ℤ) := phasePow_norm (generator i) (generator_norm i) k
  simp [lattice,normSq_gaussianMul,h]

theorem square_after_scaling (x k : ℚ) (hk : k ≠ 0) :
    IsSquare (x*k^2) ↔ IsSquare x := by
  have hs : IsSquare (k^2) := (isSquare_iff_exists_sq _).mpr ⟨k,rfl⟩
  exact ⟨fun h => by simpa [hk] using h.div hs, fun h => h.mul hs⟩

theorem remaining_edges (m a b : ℤ)
    (hc : IsSquare m) (ha : IsSquare (m+a)) (ha' : IsSquare (m-a))
    (hb : IsSquare (m+b)) (hb' : IsSquare (m-b)) :
    (∀ i j, IsSquare (grid m a b i j)) ↔
      IsSquare (m-a-b) ∧ IsSquare (m-a+b) ∧ IsSquare (m+a-b) ∧ IsSquare (m+a+b) := by
  constructor
  · intro h
    exact ⟨by simpa [grid] using h 0 1, by simpa [grid] using h 1 0,
      by simpa [grid] using h 1 2, by simpa [grid] using h 2 1⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩ i j
    fin_cases i <;> fin_cases j <;> simp [grid,hc,ha,ha',hb,hb',h₁,h₂,h₃,h₄]

theorem valuation_independence (a b c d : ℤ)
    (h₅ : -2*a+b-d=0) (h₁₃ : -b=0) (h₂₅₇ : -c=0) (h₁₄₉₃₈₁ : -d=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  omega

theorem box_census :
    ((2*5+1)^4-1 : ℕ)/2=7320 ∧ 7320*(7320-1)/2=26787540 := by
  decide +kernel

def BoardCheck (e : ℕ) (x y : ℤ) : Prop :=
  let m := (e:ℤ)^2
  let g := grid m x y
  10^15 < e ∧ Nat.gcd (e^2) (Nat.gcd x.natAbs y.natAbs)=1 ∧
  (∀ i j, 0 < g i j) ∧ g.Injective2 ∧ Lines g (3*m) ∧
  (∀ i j, IsSquare (g i j) ↔ (i=1 ↔ j=1))

theorem least_center_board :
    BoardCheck 1111146840373817 1170250939966429273541958231720 20662467932696689369050705120 := by
  unfold BoardCheck Function.Injective2 Lines
  decide +kernel

theorem least_both_high_board :
    BoardCheck 1120588366015625 51596773856887597261306358544 1130772713566155694412040509184 := by
  unfold BoardCheck Function.Injective2 Lines
  decide +kernel

theorem least_center_products :
    box 5 ![0,1,0,1] ∧ box 5 ![2,4,0,0] ∧
    lattice ![0,1,0,1]=(295177299140/505756413461,410682251661/505756413461) ∧
    lattice ![2,4,0,0]=(239/28561,28560/28561) ∧
    Nat.lcm 505756413461 28561=1111146840373817 ∧
    offset (lattice ![0,1,0,1])=1170250939966429273541958231720/1111146840373817^2 ∧
    offset (lattice ![2,4,0,0])=20662467932696689369050705120/1111146840373817^2 := by
  unfold box
  decide +kernel

theorem least_both_high_products :
    box 5 ![3,-2,-3,0] ∧ box 5 ![4,0,-1,0] ∧
    lattice ![3,-2,-3,0]=(1120351748952136/1120588366015625,-23027042134377/1120588366015625) ∧
    lattice ![4,0,-1,0]=(53365023/100390625,85032064/100390625) ∧
    Nat.lcm 1120588366015625 100390625=1120588366015625 ∧
    offset (lattice ![3,-2,-3,0])=51596773856887597261306358544/1120588366015625^2 ∧
    offset (lattice ![4,0,-1,0])=1130772713566155694412040509184/1120588366015625^2 := by
  unfold box
  decide +kernel

#print axioms valuation_independence
#print axioms box_census
#print axioms least_center_board
#print axioms least_both_high_board
#print axioms least_center_products
#print axioms least_both_high_products
#print axioms ofRoots_norm
#print axioms offset_squares
#print axioms generator_values
#print axioms generator_norm
#print axioms lattice_squares
#print axioms square_after_scaling
#print axioms remaining_edges

end MagicSquares.Witness.GaussianLattice
