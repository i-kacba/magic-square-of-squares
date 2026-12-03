import MagicSquareResearch.Cyclic

/-! Eliminating a common projection from four powers of one rational phase. -/

namespace MagicSquareCenter.Cyclic

open Polynomial MagicSquareCenter.Rotation
open MagicSquares.Witness.Rotation (gaussianMul normSq_gaussianMul)

private noncomputable def lower (terms : List (ℤ × ℕ)) : ℤ[X] :=
  (terms.map fun t => C t.1*sinePolynomial t.2).sum

private theorem lower_degree (terms : List (ℤ × ℕ)) (n : ℕ)
    (h : ∀ t ∈ terms, t.2 < n) : (lower terms).degree < (n : WithBot ℕ) := by
  induction terms with
  | nil => simp [lower]
  | cons t ts ih =>
    have ht := h t (by simp)
    have current : (C t.1*sinePolynomial t.2).degree < (n : WithBot ℕ) := by
      by_cases hz : t.1 = 0
      · simp [hz]
      · rw [degree_mul,degree_C hz,(sinePolynomial_monic_degree _).2,zero_add]
        exact_mod_cast ht
    change (C t.1*sinePolynomial t.2+lower ts).degree < _
    exact (degree_add_le _ _).trans_lt (max_lt current (ih (fun u hu => h u (by simp [hu]))))

private theorem lower_eval (u : Point) (hu : normSq u = 1) (terms : List (ℤ × ℕ)) :
    u.2 * aeval (2*u.1) (lower terms) =
    (terms.map (fun t => (t.1:ℚ)*(phasePower u (t.2+1)).2)).sum := by
  induction terms with
  | nil => simp [lower]
  | cons t ts ih =>
    change u.2 * aeval (2*u.1) (C t.1*sinePolynomial t.2 + lower ts) =
      (t.1:ℚ)*(phasePower u (t.2+1)).2 + (ts.map (fun v => (v.1:ℚ)*(phasePower u (v.2+1)).2)).sum
    rw [map_add,map_mul,aeval_C,mul_add,ih,phasePower_imag u hu]
    change u.2*((t.1:ℚ)*aeval (2*u.1) (sinePolynomial t.2)) + _ = (t.1:ℚ)*(u.2*aeval (2*u.1) (sinePolynomial t.2)) + _
    ring

/-- A coefficient dividing two at the unique highest frequency obstructs an
integer relation between any finite number of lower projections. -/
theorem highest_frequency_obstruction (u : Point) (hu : normSq u = 1)
    (hx : u.1 ≠ 0) (hy : u.2 ≠ 0) (n : ℕ) (k : ℤ) (hk : k ∣ 2)
    (terms : List (ℤ × ℕ)) (bounds : ∀ t ∈ terms, t.2 < n) :
    (k:ℚ)*(phasePower u (n+1)).2 +
      (terms.map (fun t => (t.1:ℚ)*(phasePower u (t.2+1)).2)).sum ≠ 0 := by
  intro rel
  obtain ⟨l,hl⟩ := hk
  have kn : k ≠ 0 := by rintro rfl; norm_num at hl
  let P := C k*sinePolynomial n + lower terms
  have ld : P.leadingCoeff = k := by
    have dn : (C k*sinePolynomial n).degree = (n:WithBot ℕ) := by
      rw [degree_mul,degree_C kn,(sinePolynomial_monic_degree _).2,zero_add]
    change (C k*sinePolynomial n + lower terms).leadingCoeff = k
    rw [leadingCoeff_add_of_degree_lt' (by rw [dn]; exact lower_degree terms n bounds),
      leadingCoeff_mul,leadingCoeff_C,(sinePolynomial_monic_degree _).1.leadingCoeff,mul_one]
  have zero : aeval (2*u.1) P = 0 := by
    rw [← lower_eval u hu,phasePower_imag u hu] at rel
    change aeval (2*u.1) (C k*sinePolynomial n+lower terms) = 0
    rw [map_add,map_mul,aeval_C]
    apply mul_left_cancel₀ hy
    linear_combination rel
  have integral := isIntegral_leadingCoeff_smul P (2*u.1) zero
  rw [ld,zsmul_eq_mul] at integral
  have L := (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := l)).mul integral
  have hl' : (2:ℚ) = (k:ℚ)*l := by exact_mod_cast hl
  apply (integral_four_axis u hu ?_).elim hx hy
  have eq : 4*u.1 = (l:ℚ)*((k:ℚ)*(2*u.1)) := by linear_combination 2*u.1*hl'
  rw [eq]
  exact L

private theorem power_norm (u : Point) (hu : normSq u=1) (i : ℕ) : normSq (phasePower u i)=1 := by
  induction i with
  | zero => norm_num [phasePower,normSq]
  | succ n ih => simp only [phasePower,normSq_gaussianMul,hu,ih,mul_one]

private theorem power_add (u : Point) (i j : ℕ) :
    phasePower u (i+j) = gaussianMul (phasePower u i) (phasePower u j) := by
  induction i with
  | zero => simp [phasePower,MagicSquares.Witness.Rotation.gaussianMul]
  | succ i ih =>
    rw [Nat.succ_add,phasePower,ih,phasePower]
    apply Prod.ext <;> dsimp [MagicSquares.Witness.Rotation.gaussianMul] <;> ring

private theorem power_cross (u : Point) (hu : normSq u=1) {i j : ℕ} (h : i ≤ j) :
    cross (phasePower u i) (phasePower u j) = (phasePower u (j-i)).2 := by
  nth_rw 1 [show j = i+(j-i) by omega]
  rw [power_add]
  have norm := power_norm u hu i
  dsimp [cross,MagicSquares.Witness.Rotation.gaussianMul,normSq] at *
  linear_combination (phasePower u (j-i)).2 * norm

private def linearPoint (v : Fin 4 → ℤ) (p : Fin 4 → Point) : Point :=
  (∑ i, (v i:ℚ)*(p i).1, ∑ i, (v i:ℚ)*(p i).2)

def minor (v w : Fin 4 → ℤ) (i j : Fin 4) := v i*w j - v j*w i

private theorem expand_cross (v w : Fin 4 → ℤ) (p : Fin 4 → Point) :
    cross (linearPoint v p) (linearPoint w p) =
      (minor v w 0 3:ℚ)*cross (p 0) (p 3) +
      ((minor v w 0 1:ℚ)*cross (p 0) (p 1) +
      ((minor v w 0 2:ℚ)*cross (p 0) (p 2) +
      ((minor v w 1 2:ℚ)*cross (p 1) (p 2) +
      ((minor v w 1 3:ℚ)*cross (p 1) (p 3) +
       (minor v w 2 3:ℚ)*cross (p 2) (p 3))))) := by
  simp [linearPoint,cross,minor,Fin.sum_univ_succ]
  ring

/-- Two linear layout relations on four ordered frequencies have no
simultaneous nonzero projection if the extreme column minor divides two. -/
theorem four_powers_no_projection (u : Point) (hu : normSq u=1)
    (hx : u.1 ≠ 0) (hy : u.2 ≠ 0) (n : Fin 4 → ℕ)
    (h01 : n 0 < n 1) (h12 : n 1 < n 2) (h23 : n 2 < n 3)
    (v w : Fin 4 → ℤ) (hm : minor v w 0 3 ∣ 2) :
    ¬ ∃ q : Point, q ≠ (0,0) ∧
      (∑ i, (v i:ℚ)*project q (phasePower u (n i))) = 0 ∧
      (∑ i, (w i:ℚ)*project q (phasePower u (n i))) = 0 := by
  rintro ⟨q,hq,hv,hw⟩
  let p (i : Fin 4) := phasePower u (n i)
  have orth (f : Fin 4 → ℤ) :
      project q (linearPoint f p) = ∑ i, (f i:ℚ)*project q (p i) := by
    simp [project,linearPoint,Fin.sum_univ_succ]; ring
  have v0 : project q (linearPoint v p) = 0 := (orth v).trans hv
  have w0 : project q (linearPoint w p) = 0 := (orth w).trans hw
  have det : cross (linearPoint v p) (linearPoint w p) = 0 := by
    let V := linearPoint v p
    let W := linearPoint w p
    change q.1*V.1 + q.2*V.2 = 0 at v0
    change q.1*W.1 + q.2*W.2 = 0 at w0
    change V.1*W.2-V.2*W.1=0
    by_cases h : q.1 = 0
    · have h2 : q.2 ≠ 0 := fun h2 => hq (Prod.ext h h2)
      apply mul_left_cancel₀ h2
      linear_combination V.1*w0-W.1*v0
    · apply mul_left_cancel₀ h
      linear_combination W.2*v0-V.2*w0
  rw [expand_cross] at det
  dsimp only [p] at det
  simp only [power_cross u hu (show n 0 ≤ n 3 by omega), power_cross u hu h01.le,
    power_cross u hu (show n 0 ≤ n 2 by omega),power_cross u hu h12.le,
    power_cross u hu (show n 1 ≤ n 3 by omega),power_cross u hu h23.le] at det
  let term (i j : Fin 4) := (minor v w i j,n j-n i-1)
  let terms := [term 0 1, term 0 2, term 1 2, term 1 3, term 2 3]
  have bounds : ∀ t ∈ terms, t.2 < n 3-n 0-1 := by
    intro t ht
    simp [terms] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> dsimp [term] <;> omega
  apply highest_frequency_obstruction u hu hx hy (n 3-n 0-1) (minor v w 0 3) hm terms bounds
  simp only [terms,term,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simpa only [show n 3-n 0-1+1 = n 3-n 0 by omega,show n 1-n 0-1+1 = n 1-n 0 by omega,
    show n 2-n 0-1+1 = n 2-n 0 by omega,show n 2-n 1-1+1 = n 2-n 1 by omega,
    show n 3-n 1-1+1 = n 3-n 1 by omega,show n 3-n 2-1+1 = n 3-n 2 by omega] using det

private def Axial (p : Point) : Prop :=
  p=(1,0) ∨ p=(-1,0) ∨ p=(0,1) ∨ p=(0,-1)

private theorem axial_of_coordinate (u : Point) (hu : normSq u=1) (h : u.1=0 ∨ u.2=0) :
    Axial u := by
  obtain ⟨x,y⟩ := u
  change x=0 ∨ y=0 at h
  change x^2+y^2=1 at hu
  rcases h with rfl | rfl
  · have H : (y-1)*(y+1)=0 := by nlinarith
    rcases mul_eq_zero.mp H with h | h <;> unfold Axial <;>
      first | exact Or.inr (Or.inr (Or.inl (Prod.ext rfl (by dsimp; linarith)))) |
        exact Or.inr (Or.inr (Or.inr (Prod.ext rfl (by dsimp; linarith))))
  · have H : (x-1)*(x+1)=0 := by nlinarith
    rcases mul_eq_zero.mp H with h | h <;> unfold Axial <;>
      first | exact Or.inl (Prod.ext (by dsimp; linarith) rfl) |
        exact Or.inr (Or.inl (Prod.ext (by dsimp; linarith) rfl))

private theorem axial_power (u : Point) (hu : Axial u) (n : ℕ) : Axial (phasePower u n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    change Axial (gaussianMul u (phasePower u n))
    generalize phasePower u n = w at ih ⊢
    rcases hu with rfl | rfl | rfl | rfl <;> rcases ih with rfl | rfl | rfl | rfl <;>
      norm_num [Axial, MagicSquares.Witness.Rotation.gaussianMul]

private theorem axial_collision {u : Point} (hu : Axial u) (q : Point) (n : Fin 4 → ℕ) :
    ¬ Function.Injective (fun i => |project q (phasePower u (n i))|) := by
  intro inj
  have two (i : Fin 4) : |project q (phasePower u (n i))| = |q.1| ∨
      |project q (phasePower u (n i))| = |q.2| := by
    rcases axial_power u hu (n i) with h | h | h | h <;> simp [h,project]
  have h01 := inj.ne (by decide : (0:Fin 4) ≠ 1)
  have h02 := inj.ne (by decide : (0:Fin 4) ≠ 2)
  have h12 := inj.ne (by decide : (1:Fin 4) ≠ 2)
  rcases two 0 with h | h <;> rcases two 1 with j | j <;> rcases two 2 with k | k <;> grind

/-- Columns of the two equations A+B−C=0 and A−B−D=0, reordered by
increasing frequency. Each column may be independently negated. -/
def layoutRow (second : Bool) (order : Equiv.Perm (Fin 4)) (neg : Fin 4 → Bool) (i : Fin 4) : ℤ :=
  (if neg i then -1 else 1) *
    (if second then ![1,-1,0,-1] else ![1,1,-1,0]) (order i)

private theorem extreme_minor_dvd_two (order : Equiv.Perm (Fin 4)) (neg : Fin 4 → Bool) :
    minor (layoutRow false order neg) (layoutRow true order neg) 0 3 ∣ 2 := by
  have h := order.injective.ne (by decide : (0:Fin 4) ≠ 3)
  unfold minor layoutRow
  generalize order 0 = i at h ⊢
  generalize order 3 = j at h ⊢
  rcases hx : neg 0 with _ | _ <;> rcases hy : neg 3 with _ | _ <;>
    fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- No common projection of four distinct cyclic powers gives all four
distinct absolute offsets of a magic square. The ordering and all signs are arbitrary. -/
theorem signed_cyclic_layout_excluded (u : Point) (hu : normSq u=1)
    (n : Fin 4 → ℕ) (h01 : n 0 < n 1) (h12 : n 1 < n 2) (h23 : n 2 < n 3)
    (order : Equiv.Perm (Fin 4)) (neg : Fin 4 → Bool) (q : Point) (hq : q ≠ (0,0))
    (distinct : Function.Injective (fun i => |project q (phasePower u (n i))|)) :
    ¬ ((∑ i, (layoutRow false order neg i:ℚ)*project q (phasePower u (n i))) = 0 ∧
       (∑ i, (layoutRow true order neg i:ℚ)*project q (phasePower u (n i))) = 0) := by
  intro eq
  by_cases hx : u.1=0
  · exact axial_collision (axial_of_coordinate u hu (.inl hx)) q n distinct
  by_cases hy : u.2=0
  · exact axial_collision (axial_of_coordinate u hu (.inr hy)) q n distinct
  exact four_powers_no_projection u hu hx hy n h01 h12 h23 _ _
    (extreme_minor_dvd_two order neg) ⟨q,hq,eq⟩

#print axioms signed_cyclic_layout_excluded
#print axioms highest_frequency_obstruction
#print axioms four_powers_no_projection

end MagicSquareCenter.Cyclic
