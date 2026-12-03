import MagicSquareResearch.MixedSlopeDen
import MagicSquareResearch.MixedPairResultantHeight
import MagicSquareResearch.SquarefreeDoublePairMixed

/-! Effective complementary-block bounds in all four mixed placements. -/
namespace MagicSquareCenter.SquarefreeDoublePair

open OffsetDenominator.Profile

private def flipCol (j : Fin 3) : Fin 3 := ![2,1,0] j

private theorem flipCol_twice (j : Fin 3) : flipCol (flipCol j)=j := by
  fin_cases j <;> rfl

private theorem grid_flip {m a b : ℤ} (i j : Fin 3) :
    grid m b a i j=grid m a b i (flipCol j) := by
  fin_cases i <;> fin_cases j <;> simp [grid,flipCol] <;> ring

private theorem grid_transpose {m a b : ℤ} (i j : Fin 3) :
    grid m a (-b) i j=grid m a b j i := by
  fin_cases i <;> fin_cases j <;> simp [grid] <;> ring

private theorem physical_flip {m a b : ℤ} (prim : Primitive (grid m a b))
    (sq : ∀ i j, PositiveSquare (grid m a b i j)) :
    Primitive (grid m b a) ∧ ∀ i j, PositiveSquare (grid m b a i j) := by
  constructor
  · intro p hp Div
    apply prim p hp
    intro i j
    have E := Div i (flipCol j)
    rw [grid_flip,flipCol_twice] at E
    exact E
  · intro i j
    rw [grid_flip]
    exact sq i (flipCol j)

private theorem physical_transpose {m a b : ℤ} (prim : Primitive (grid m a b))
    (sq : ∀ i j, PositiveSquare (grid m a b i j)) :
    Primitive (grid m a (-b)) ∧ ∀ i j, PositiveSquare (grid m a (-b) i j) := by
  constructor
  · intro p hp Div
    apply prim p hp
    intro i j
    simpa only [grid_transpose] using Div j i
  · intro i j
    rw [grid_transpose]
    exact sq j i

private theorem gcd_recovered {e : ℕ} (he : 0<e) {a b : ℤ} {j : Fin 4}
    (eq : (normalizedCorner e (directions a b j)).den=(e/offsetGCD e a b j)^2) :
    e/(normalizedCorner e (directions a b j)).den.sqrt=offsetGCD e a b j := by
  let g := offsetGCD e a b j
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ he
  have gd : g ∣ e := Nat.gcd_dvd_left ..
  rw [eq,Nat.sqrt_eq']
  change e/(e/g)=g
  obtain ⟨k,E⟩ := gd
  have kp : 0<k := Nat.pos_of_ne_zero (fun Z => by simp [E,Z] at he)
  rw [E,Nat.mul_div_cancel_left _ gp,Nat.mul_div_cancel _ kp]

private theorem mixed_four_cases (i j : Fin 4)
    (mixed : min i.val j.val < 2 ∧ 2 ≤ max i.val j.val) :
    (min i.val j.val=0 ∧ max i.val j.val=2) ∨
    (min i.val j.val=0 ∧ max i.val j.val=3) ∨
    (min i.val j.val=1 ∧ max i.val j.val=2) ∨
    (min i.val j.val=1 ∧ max i.val j.val=3) := by
  revert mixed
  fin_cases i <;> fin_cases j <;> decide

private theorem mixed_fourth_power {e k : ℕ} {a b : ℤ}
    (he : 0<e) (sf : Squarefree e) (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (T : PositiveMixedTest (normalizedCorner e a) (normalizedCorner e b)) (ke : k∣e)
    (full : ∀ p : ℕ, p.Prime → p∣k → ¬(p:ℤ)∣a ∧ ¬(p:ℤ)∣b ∧ ¬(p:ℤ)∣a+b) :
    k^4 ≤ 255*(e.gcd a.natAbs * e.gcd (a+b).natAbs)^12 := by
  obtain ⟨P,pos,_⟩ := T
  have E := mixed_slope_den he sf prim sq P pos
  have B := mixed_full_divisor_bound he.ne' P pos ke (fun p hp pk => by
    have mod4 := primitive_center_prime_mod_four hp (pk.trans ke) prim sq
    exact ⟨by omega,full p hp pk⟩)
  rwa [E,←pow_mul] at B

/-- At either ordering of any corner–edge mixed placement, the two observed
doubled-column denominators determine the product of the balanced blocks.
The complement and center then satisfy the stated strict bounds. -/
theorem mixed_layout_block_bounds {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    {σ : Equiv.Perm (Fin 4)} (T : ArithmeticTest e a b σ)
    (mixed : min (σ.symm 2).val (σ.symm 3).val < 2 ∧ 2 ≤ max (σ.symm 2).val (σ.symm 3).val)
    (L : BalancedLayoutTest (normalizedCorner e a) (normalizedCorner e b) (σ.symm 2) (σ.symm 3)) :
    let D (j : Fin 4) := (normalizedCorner e (directions a b j)).den
    let g := e/(D (σ.symm 2)).sqrt
    let h := e/(D (σ.symm 3)).sqrt
    let k := e/(g*h)
    e=k*(g*h) ∧ k^4≤255*(g*h)^12 ∧ k<4*(g*h)^3 ∧ e<4*(g*h)^4 := by
  unfold ArithmeticTest at T
  dsimp only at T ⊢
  let g := offsetGCD e a b (σ.symm 2)
  let h := offsetGCD e a b (σ.symm 3)
  have d2 : (normalizedCorner e (directions a b (σ.symm 2))).den=(e/g)^2 := by
    simpa [g] using T.2.1 2
  have d3 : (normalizedCorner e (directions a b (σ.symm 3))).den=(e/h)^2 := by
    simpa [h] using T.2.1 3
  rw [gcd_recovered he d2,gcd_recovered he d3]
  let k := e/(g*h)
  have gh : g*h∣e := T.2.2.2.2.2.1
  have eq : e=k*(g*h) := (Nat.div_mul_cancel gh).symm
  have ke : k∣e := ⟨g*h,eq⟩
  have cop : k.Coprime (g*h) := Nat.coprime_of_squarefree_mul (eq ▸ sf)
  have full (p : ℕ) (hp : p.Prime) (pk : p∣k) (j : Fin 4) :
      ¬(p:ℤ)∣directions a b j := by
    intro dj
    have D : p∣offsetGCD e a b j := Nat.dvd_gcd (pk.trans ke) (Int.natCast_dvd.mp dj)
    have E := T.1 (σ j)
    rw [σ.symm_apply_apply] at E
    rw [E] at D
    have no : ¬p∣g*h := fun hd => ((Nat.Prime.not_coprime_iff_dvd).mpr ⟨p,hp,pk,hd⟩) cop
    generalize σ j=l at D
    fin_cases l
    · exact hp.not_dvd_one D
    · exact hp.not_dvd_one D
    · exact no (D.trans (dvd_mul_right g h))
    · exact no (D.trans (dvd_mul_left h g))
  let i := σ.symm 2
  let j := σ.symm 3
  let l := min i.val j.val
  let u := max i.val j.val
  have product : g*h=offsetGCD e a b ⟨l,by dsimp [l]; exact (min_le_left ..).trans_lt i.isLt⟩ *
      offsetGCD e a b ⟨u,by dsimp [u]; exact max_lt i.isLt j.isLt⟩ := by
    rcases le_total i.val j.val with le|le
    · simp [l,u,min_eq_left le,max_eq_right le,g,h,i,j]
    · simp [l,u,min_eq_right le,max_eq_left le,g,h,i,j,mul_comm]
  change min i.val j.val < 2 ∧ 2 ≤ max i.val j.val at mixed
  change BalancedLayoutTest (normalizedCorner e a) (normalizedCorner e b) i j at L
  have W : k^4≤255*(g*h)^12 := by
    unfold BalancedLayoutTest at L
    change (match (l,u) with
      | (0,2) => PositiveMixedTest (normalizedCorner e a) (normalizedCorner e b)
      | (0,3) => PositiveMixedTest (normalizedCorner e a) (-(normalizedCorner e b))
      | (1,2) => PositiveMixedTest (normalizedCorner e b) (normalizedCorner e a)
      | (1,3) => PositiveMixedTest (normalizedCorner e b) (-(normalizedCorner e a))
      | _ => LayoutTest (normalizedCorner e a) (normalizedCorner e b) i j) at L
    rcases mixed_four_cases i j mixed with ⟨lo,hi⟩|⟨lo,hi⟩|⟨lo,hi⟩|⟨lo,hi⟩
    all_goals
      change l=_ at lo
      change u=_ at hi
      simp only [lo,hi] at L
      simp [lo,hi,offsetGCD,directions] at product
      rw [product]
    · exact mixed_fourth_power he sf prim sq L ke (fun p hp pk =>
        ⟨full p hp pk 0,full p hp pk 1,full p hp pk 2⟩)
    · obtain ⟨prim',sq'⟩ := physical_transpose prim sq
      have L' : PositiveMixedTest (normalizedCorner e a) (normalizedCorner e (-b)) := by
        simpa only [normalizedCorner,Int.cast_neg,neg_div] using L
      have B := mixed_fourth_power he sf prim' sq' L' ke (fun p hp pk =>
        ⟨full p hp pk 0,fun d => full p hp pk 1 (dvd_neg.mp d),
          by simpa [directions,sub_eq_add_neg] using full p hp pk 3⟩)
      simpa [sub_eq_add_neg] using B
    · obtain ⟨prim',sq'⟩ := physical_flip prim sq
      have B := mixed_fourth_power he sf prim' sq' L ke (fun p hp pk =>
        ⟨full p hp pk 1,full p hp pk 0,by simpa [directions,add_comm] using full p hp pk 2⟩)
      simpa [add_comm a b] using B
    · obtain ⟨pr,ss⟩ := physical_flip prim sq
      obtain ⟨prim',sq'⟩ := physical_transpose pr ss
      have L' : PositiveMixedTest (normalizedCorner e b) (normalizedCorner e (-a)) := by
        simpa only [normalizedCorner,Int.cast_neg,neg_div] using L
      have same : b+(-a)=-(a-b) := by ring
      have B := mixed_fourth_power he sf prim' sq' L' ke (fun p hp pk =>
        ⟨full p hp pk 1,fun d => full p hp pk 0 (dvd_neg.mp d),
          fun d => full p hp pk 3 (dvd_neg.mp (same ▸ d))⟩)
      rw [same,Int.natAbs_neg] at B
      exact B
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ he
  have hp : 0<h := Nat.gcd_pos_of_pos_left _ he
  have powpos : 0<(g*h)^12 := pow_pos (Nat.mul_pos gp hp) 12
  have bound : k<4*(g*h)^3 := by
    by_contra! contra
    have low := pow_le_pow_left' contra 4
    rw [mul_pow,←pow_mul] at low
    norm_num at low
    omega
  have center : e<4*(g*h)^4 := by
    rw [eq]
    calc
      k*(g*h) < (4*(g*h)^3)*(g*h) := Nat.mul_lt_mul_of_pos_right bound (Nat.mul_pos gp hp)
      _ = _ := by ring
  exact ⟨eq,W,bound,center⟩

#print axioms mixed_layout_block_bounds
end MagicSquareCenter.SquarefreeDoublePair
