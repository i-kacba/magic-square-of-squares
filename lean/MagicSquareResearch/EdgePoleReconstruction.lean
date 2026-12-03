import MagicSquareResearch.EdgePoleCenterGrid

/-! Reconstruction with the least integral scale on the 24/25 edge. -/
namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness MagicSquares.Witness.SmoothEdge

private theorem scale_data {v : ℚ} (six : SixSquares v) :
    ∃ (f : ℕ) (k : ℤ), 0<f ∧ v.den=f^2 ∧ v.num=2*k ∧ (f:ℚ)^2*v=2*(k:ℚ) := by
  obtain ⟨r,rr⟩ := (six 0).exists_sq
  change 25+v=r^2 at rr
  have den : v.den=r.den^2 := by simpa using congrArg Rat.den rr
  let f := r.den
  have ev : (f:ℚ)^2*v=(v.num:ℚ) := by
    have H := v.num_div_den
    rw [div_eq_iff (by exact_mod_cast v.den_ne_zero : (v.den:ℚ)≠0)] at H
    rw [den] at H
    push_cast at H
    exact (mul_comm ..).trans H.symm
  have sq : IsSquare (2*(26*(f:ℤ)^2+v.num)) := by
    apply Rat.isSquare_intCast_iff.mp
    have H := (IsSquare.sq (f:ℚ)).mul (six 2)
    change IsSquare ((f:ℚ)^2*(2*(26+v))) at H
    have eq : ((2*(26*(f:ℤ)^2+v.num):ℤ):ℚ)=(f:ℚ)^2*(2*(26+v)) := by
      push_cast
      linear_combination -2*ev
    rw [eq]
    exact H
  obtain ⟨n,hn⟩ := sq.exists_sq
  have dn : (2:ℤ) ∣ n^2 := hn ▸ dvd_mul_right 2 _
  obtain ⟨u,eu⟩ := Int.prime_two.dvd_of_dvd_pow dn
  let k := u^2-13*(f:ℤ)^2
  have en : v.num=2*k := by dsimp [k]; rw [eu] at hn; nlinarith only [hn]
  exact ⟨f,k,r.den_pos,den,en,ev.trans (by exact_mod_cast en)⟩

/-- Every in-range six-square lift gives the primitive integer board at root 5f,
where f² is its reduced denominator. The endpoint collision is allowed here. -/
theorem six_to_primitive_grid {v : ℚ} (lo : -25<v) (hi : v<25) (six : SixSquares v) :
    ∃ (f : ℕ) (a b : ℤ), 0<f ∧ v.den=f^2 ∧ a+b=24*(f:ℤ)^2 ∧ a-b=v.num ∧
      Primitive (grid (((5*f:ℕ):ℤ)^2) a b) ∧
      (∀ i j, PositiveSquare (grid (((5*f:ℕ):ℤ)^2) a b i j)) ∧
      ((grid (((5*f:ℕ):ℤ)^2) a b).Injective2 ↔ v^2≠576) := by
  obtain ⟨f,k,fp,den,en,ev⟩ := scale_data six
  let a := 12*(f:ℤ)^2+k
  let b := 12*(f:ℤ)^2-k
  let m := ((5*f:ℕ):ℤ)^2
  have sum : a+b=24*(f:ℤ)^2 := by dsimp [a,b]; ring
  have diff : a-b=v.num := by rw [en]; dsimp [a,b]; ring
  have F : (0:ℚ)<(f:ℚ) := by exact_mod_cast fp
  have formpos (i : Fin 6) : 0<forms v i := by
    fin_cases i <;> simp [forms] <;> linarith
  have cell (z : ℤ) (i : Fin 6) (t : ℚ) (tp : 0<t) (eq : (z:ℚ)=t^2*forms v i) :
      PositiveSquare z := by
    have pos : (0:ℚ)<(z:ℚ) := eq ▸ mul_pos (sq_pos_of_pos tp) (formpos i)
    have sqz : IsSquare (z:ℚ) := eq ▸ (IsSquare.sq _).mul (six i)
    obtain ⟨r,rr⟩ := (Rat.isSquare_intCast_iff.mp sqz).exists_sq
    exact ⟨by exact_mod_cast pos,r.natAbs,by simpa using rr⟩
  have integral (z : ℤ) (r : ℕ) (rp : 0<r) (eq : z=(r:ℤ)^2) : PositiveSquare z :=
    ⟨eq ▸ (by positivity),r,eq⟩
  have sq (i j : Fin 3) : PositiveSquare (grid m a b i j) := by
    fin_cases i <;> fin_cases j
    · apply cell _ 4 ((f:ℚ)/2) (by positivity)
      simp [grid,m,a,forms]; linear_combination -ev/2
    · apply integral _ f fp
      simp [grid,m,a,b]; ring
    · apply cell _ 5 ((f:ℚ)/2) (by positivity)
      simp [grid,m,b,forms]; linear_combination ev/2
    · apply cell _ 1 (f:ℚ) F
      simp [grid,m,a,b,forms]; linear_combination ev
    · apply integral _ (5*f) (by positivity)
      rfl
    · apply cell _ 0 (f:ℚ) F
      simp [grid,m,a,b,forms]; linear_combination -ev
    · apply cell _ 2 ((f:ℚ)/2) (by positivity)
      simp [grid,m,b,forms]; linear_combination -ev/2
    · apply integral _ (7*f) (by positivity)
      simp [grid,m,a,b]; ring
    · apply cell _ 3 ((f:ℚ)/2) (by positivity)
      simp [grid,m,a,forms]; linear_combination ev/2
  refine ⟨f,a,b,fp,den,sum,diff,?_,sq,?_⟩
  · intro p hp allp
    have entry : grid m a b 0 1=(f:ℤ)^2 := by simp [grid,m,a,b]; ring
    have pf2 := allp 0 1
    change (p:ℤ) ∣ grid m a b 0 1 at pf2
    rw [entry] at pf2
    have pd : p∣v.den := by rw [den]; exact_mod_cast pf2
    have pw := dvd_sub (allp 1 2) (allp 1 1)
    have d : grid m a b 1 2-grid m a b 1 1=v.num := by change m+a-b-m=_; omega
    change (p:ℤ) ∣ grid m a b 1 2-grid m a b 1 1 at pw
    rw [d] at pw
    exact hp.not_dvd_one (v.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp pw) pd)
  · rw [MagicSquareCollisions.distinct_iff sq]
    have f0 : (f:ℚ)^2≠0 := by positivity
    have va : v= -24 ↔ a=0 := by
      have ha : (a:ℚ)=12*(f:ℚ)^2+(k:ℚ) := by simp [a]
      constructor
      · intro h
        rw [h] at ev
        exact_mod_cast (show (a:ℚ)=0 by linear_combination ha-ev/2)
      · intro h
        apply mul_left_cancel₀ f0
        rw [h] at ha
        push_cast at ha
        linear_combination ev-2*ha
    have vb : v=24 ↔ b=0 := by
      have hb : (b:ℚ)=12*(f:ℚ)^2-(k:ℚ) := by simp [b]
      constructor
      · intro h
        rw [h] at ev
        exact_mod_cast (show (b:ℚ)=0 by linear_combination hb+ev/2)
      · intro h
        apply mul_left_cancel₀ f0
        rw [h] at hb
        push_cast at hb
        linear_combination ev+2*hb
    have col : v^2=576 ↔ v= -24 ∨ v=24 := by
      constructor
      · intro h
        have prod : (v+24)*(v-24)=0 := by linear_combination h
        rcases mul_eq_zero.mp prod with z|z
        · left; linarith
        · right; linarith
      · rintro (rfl|rfl) <;> norm_num
    change (¬ a=0) ∧ (¬ b=0) ↔ ¬ v^2=576
    rw [col,va,vb,not_or]

#print axioms six_to_primitive_grid
end MagicSquareCenter.EdgePole
