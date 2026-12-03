import MagicSquareResearch.Primitive
import Mathlib.Tactic

/-! Row and column contents on the arithmetic rearrangement of a full square. -/
namespace MagicSquareCenter.CubeCore

def position : Fin 3 → Fin 3 → Fin 3 × Fin 3 :=
  ![![(0,1),(2,2),(1,0)], ![(2,0),(1,1),(0,2)], ![(1,2),(0,0),(2,1)]]

def value (g : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) : ℤ :=
  g (position i j).1 (position i j).2

def axis (i : Fin 3) : ℤ := ![-1,0,1] i

theorem value_grid (m a b : ℤ) (i j : Fin 3) :
    value (grid m a b) i j = m + axis i * a + axis j * b := by
  fin_cases i <;> fin_cases j <;> simp [value,position,grid,axis] <;> ring

theorem position_surjective : ∀ i j : Fin 3, ∃ r s : Fin 3, position r s = (i,j) := by decide

def root (g : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) : ℕ := (value g i j).toNat.sqrt

theorem root_sq {g : Fin 3 → Fin 3 → ℤ} (sq : ∀ i j, PositiveSquare (g i j)) (i j : Fin 3) :
    ((root g i j : ℕ) : ℤ)^2 = value g i j := by
  obtain ⟨_,x,h⟩ := sq (position i j).1 (position i j).2
  change value g i j = (x:ℤ)^2 at h
  have hx : value g i j = ((x^2:ℕ):ℤ) := by simpa using h
  unfold root
  rw [hx, Int.toNat_natCast, Nat.sqrt_eq', Nat.cast_pow]

def content (x : Fin 3 → ℕ) := (x 0).gcd ((x 1).gcd (x 2))
def row (h : Fin 3 → Fin 3 → ℕ) (i : Fin 3) := content (h i)
def col (h : Fin 3 → Fin 3 → ℕ) (j : Fin 3) := content fun i => h i j
def residual (h : Fin 3 → Fin 3 → ℕ) (i j : Fin 3) := h i j / (row h i * col h j)

theorem content_dvd (x : Fin 3 → ℕ) (i : Fin 3) : content x ∣ x i := by
  fin_cases i
  · exact Nat.gcd_dvd_left .. 
  · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
  · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)

private theorem all_odd {m a b : ℤ} {e : ℕ} (hm : m = (e:ℤ)^2) (odd : Odd e)
    (sq : ∀ i j, PositiveSquare (grid m a b i j)) :
    ∀ i j, Odd (root (grid m a b) i j) := by
  let rev : Fin 3 → Fin 3 := ![2,1,0]
  have neg (i : Fin 3) : axis (rev i) = -axis i := by fin_cases i <;> decide
  intro i j
  let x := root (grid m a b) i j
  let y := root (grid m a b) (rev i) (rev j)
  have pair : (x:ℤ)^2+(y:ℤ)^2=2*(e:ℤ)^2 := by
    dsimp [x,y]
    rw [root_sq sq,root_sq sq,value_grid,value_grid,neg,neg,hm]
    ring
  have P : (x : ZMod 4)^2+(y : ZMod 4)^2=2*(e : ZMod 4)^2 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 4)) pair
  obtain ⟨k,hk⟩ := odd
  have KH : (e : ZMod 4)=2*(k : ZMod 4)+1 := by rw [hk]; push_cast; ring
  rw [KH] at P
  have local4 : ∀ x y k : ZMod 4, x^2+y^2=2*(2*k+1)^2 → x≠0 ∧ x≠2 := by decide
  have H := local4 _ _ _ P
  change Odd x
  rw [Nat.odd_iff]
  have R : x%4 ≠ 0 ∧ x%4 ≠ 2 := by
    constructor
    · simpa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using H.1
    · intro r
      apply H.2
      have E : ((x%4:ℕ) : ZMod 4) = (2:ZMod 4) := by rw [r]; decide
      simpa using E
  omega

/-- Auxiliary data on the actual positive roots, with canonical line gcds. -/
theorem board_data {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    let h := root (grid ((e:ℤ)^2) a b)
    (∀ i j, h i j = row h i * col h j * residual h i j) ∧
    (∀ i, 0 < row h i) ∧ (∀ j, 0 < col h j) ∧
    content (row h) = 1 ∧ content (col h) = 1 ∧
    (∀ i, Odd (row h i)) ∧ (∀ j, Odd (col h j)) ∧
    (∀ j, (h 0 j)^2+(h 2 j)^2=2*(h 1 j)^2) ∧
    (∀ i, (h i 0)^2+(h i 2)^2=2*(h i 1)^2) ∧
    (h 0 0)^2*(h 1 1)^2 ≠ (h 0 1)^2*(h 1 0)^2 := by
  let g := grid ((e:ℤ)^2) a b
  let h := root g
  have cell (i j : Fin 3) : (h i j : ℤ)^2 = (e:ℤ)^2+axis i*a+axis j*b :=
    (root_sq sq i j).trans (value_grid _ _ _ i j)
  have hp (i j : Fin 3) : 0 < h i j := by
    have H := (sq (position i j).1 (position i j).2).1
    change 0 < value g i j at H
    rw [←root_sq sq] at H
    apply Nat.pos_of_ne_zero
    intro hz
    change h i j = 0 at hz
    change 0 < (h i j:ℤ)^2 at H
    simp [hz] at H
  have no (p : ℕ) (pp : p.Prime) (all : ∀ i j, (p:ℤ) ∣ (h i j:ℤ)^2) : False := by
    apply prim p pp
    intro i j
    obtain ⟨r,s,eq⟩ := position_surjective i j
    have E := root_sq sq r s
    unfold value at E
    rw [eq] at E
    exact E ▸ all r s
  have dv {p n : ℕ} (hd : p∣n) : (p:ℤ)∣(n:ℤ)^2 :=
    dvd_pow (by exact_mod_cast hd) (by decide)
  have disjoint (i j : Fin 3) : (row h i).Coprime (col h j) := by
    apply Nat.coprime_of_dvd'
    intro p pp pr pc
    exfalso
    apply no p pp
    intro r s
    have E : (h r s:ℤ)^2 = (h i s:ℤ)^2 + (h r j:ℤ)^2 - (h i j:ℤ)^2 := by
      rw [cell,cell,cell,cell]; ring
    rw [E]
    exact dvd_sub (dvd_add (dv (pr.trans (content_dvd _ s))) (dv (pc.trans (content_dvd _ r))))
      (dv (pr.trans (content_dvd _ j)))
  have fac (i j : Fin 3) : h i j = row h i * col h j * residual h i j :=
    (Nat.mul_div_cancel' ((disjoint i j).mul_dvd_of_dvd_of_dvd (content_dvd _ j) (content_dvd _ i))).symm
  have D (f : Fin 3 → ℕ) (all : ∀ p : ℕ, p.Prime → (∀ i, p ∣ f i) → False) : content f = 1 := by
    by_contra ne
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd ne
    exact all p pp fun i => pd.trans (content_dvd _ i)
  have odd := all_odd (m:=(e:ℤ)^2) rfl (primitive_center_odd prim sq) sq
  have odd_factor {p n : ℕ} (od : Odd n) (pd : p∣n) : Odd p := by
    rw [Nat.odd_iff] at od ⊢
    by_contra no
    have two : 2 ∣ p := by omega
    have := two.trans pd
    omega
  have nz : a≠0 ∧ b≠0 := by
    constructor
    · intro ha
      have K := inj (show grid ((e:ℤ)^2) a b 0 0 = grid ((e:ℤ)^2) a b 1 1 by simp [grid,ha])
      exact (by decide : (0:Fin 3)≠1) K.1
    · intro hb
      have K := inj (show grid ((e:ℤ)^2) a b 0 2 = grid ((e:ℤ)^2) a b 1 1 by simp [grid,hb])
      exact (by decide : (0:Fin 3)≠1) K.1
  refine ⟨fac, fun i => Nat.pos_of_dvd_of_pos (content_dvd _ 0) (hp i 0),
    fun j => Nat.pos_of_dvd_of_pos (content_dvd _ 0) (hp 0 j),
    D _ (fun p pp pd => no p pp fun i j => dv ((pd i).trans (content_dvd _ j))),
    D _ (fun p pp pd => no p pp fun i j => dv ((pd j).trans (content_dvd _ i))),
    fun i => odd_factor (odd i 0) (content_dvd _ 0),
    fun j => odd_factor (odd 0 j) (content_dvd _ 0), ?_, ?_, ?_⟩
  · intro j
    exact_mod_cast (show (h 0 j:ℤ)^2+(h 2 j:ℤ)^2=2*(h 1 j:ℤ)^2 by
      rw [cell,cell,cell]; simp [axis]; ring)
  · intro i
    exact_mod_cast (show (h i 0:ℤ)^2+(h i 2:ℤ)^2=2*(h i 1:ℤ)^2 by
      rw [cell,cell,cell]; simp [axis]; ring)
  · intro eq
    have E : (h 0 0:ℤ)^2*(h 1 1:ℤ)^2=(h 0 1:ℤ)^2*(h 1 0:ℤ)^2 := by exact_mod_cast eq
    rw [cell,cell,cell,cell] at E
    simp [axis] at E
    exact (mul_ne_zero nz.1 nz.2) (by linear_combination -E)

#print axioms board_data

end MagicSquareCenter.CubeCore

