import MagicSquareResearch.MixedSlopeDenLocal

/-! The mixed parameter's reduced denominator on a primitive square grid. -/
namespace MagicSquareCenter.SquarefreeDoublePair

private theorem regular_of_high_units {e p : ℕ} (he : 0<e) (hp : p.Prime)
    (po : p≠2) (pe : p∣e) {a b : ℤ}
    (P : PairData (normalizedCorner e a) (normalizedCorner e a+normalizedCorner e b)
      (normalizedCorner e b) (normalizedCorner e a-normalizedCorner e b))
    (pos : P.s=2*P.r^2-1) (ha : ¬(p:ℤ)∣a) (hs : ¬(p:ℤ)∣a+b) :
    ¬p∣P.r.den := by
  by_cases hb : (p:ℤ)∣b
  · intro hd
    let x := normalizedCorner e a
    let y := normalizedCorner e b
    let r := P.r
    let n := r.num
    let d : ℤ := r.den
    have H : x^2+2*r*x*(x+y)+(x+y)^2=P.t^2 := P.high
    have L : y^2+2*(2*r^2-1)*y*(x-y)+(x-y)^2=4*r^2*P.t^2 := pos ▸ P.low
    have e0 : (e:ℚ)^2≠0 := by positivity
    have xa : x*(e:ℚ)^2=(a:ℚ) := div_mul_cancel₀ _ e0
    have yb : y*(e:ℚ)^2=(b:ℚ) := div_mul_cancel₀ _ e0
    have rn : r*(d:ℚ)=(n:ℚ) := by
      have d0 : (d:ℚ)≠0 := by dsimp [d]; exact_mod_cast r.den_ne_zero
      exact (eq_div_iff d0).mp (by simpa [n,d] using r.num_div_den.symm)
    have E : d^3*(b^2+(a-b)^2-2*b*(a-b))+
        4*n^2*d*(b*(a-b)-a^2-(a+b)^2)-8*n^3*a*(a+b)=0 := by
      apply (Int.cast_injective (α:=ℚ))
      push_cast
      rw [←xa,←yb,←rn]
      linear_combination (d:ℚ)^3*(e:ℚ)^4*(L-4*r^2*H)
    let _ : Fact p.Prime := ⟨hp⟩
    have D : (d:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr (by
      dsimp [d,r]
      exact_mod_cast hd)
    have N : (n:ZMod p)≠0 := by
      intro h
      have div := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h
      have K : p∣r.num.natAbs.gcd r.den := Nat.dvd_gcd (Int.natCast_dvd.mp div) hd
      exact hp.not_dvd_one (r.reduced.gcd_eq_one ▸ K)
    have A : (a:ZMod p)≠0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    have S : (a:ZMod p)+(b:ZMod p)≠0 := by
      rw [←Int.cast_add]
      exact fun h => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) p).mp h)
    have T : (2:ZMod p)≠0 := fun h => po
      (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h)).resolve_left hp.ne_one)
    have F := congrArg (Int.castRingHom (ZMod p)) E
    push_cast at F
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 T) (pow_ne_zero 3 N)) A) S)
      (by simpa [D,show (2:ZMod p)^3=8 by ring] using F)
  · exact (mixed_full_prime_resultant he.ne' P pos hp po pe ha hb hs).1

private theorem square_dvd_offset {e p : ℕ} (hp : p.Prime) (pe : p∣e)
    {d : ℤ} (sq : PositiveSquare ((e:ℤ)^2+d)) (pd : (p:ℤ)∣d) :
    (p:ℤ)^2∣d := by
  have E : (p:ℤ)^2∣(e:ℤ)^2 := pow_dvd_pow_of_dvd (by exact_mod_cast pe) 2
  obtain ⟨_,r,R⟩ := sq
  have pp := Nat.prime_iff_prime_int.mp hp
  have D : (p:ℤ)∣(r:ℤ)^2 := R ▸ dvd_add
    ((dvd_pow_self _ (by decide : 2≠0)).trans E) pd
  have N : (p:ℤ)^2∣(r:ℤ)^2 := pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow D) 2
  have T : d=(r:ℤ)^2-(e:ℤ)^2 := by linear_combination R
  rw [T]
  exact dvd_sub N E

/-- Exact reduced denominator of the positive mixed parameter. The doubled
physical offsets in this orientation are the corner `a` and edge `a+b`. -/
theorem mixed_slope_den {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (P : PairData (normalizedCorner e a) (normalizedCorner e a+normalizedCorner e b)
      (normalizedCorner e b) (normalizedCorner e a-normalizedCorner e b))
    (pos : P.s=2*P.r^2-1) :
    P.r.den = (e.gcd a.natAbs * e.gcd (a+b).natAbs)^2 := by
  let g := e.gcd a.natAbs
  let h := e.gcd (a+b).natAbs
  have gn : g≠0 := (Nat.gcd_pos_of_pos_left _ he).ne'
  have hn : h≠0 := (Nat.gcd_pos_of_pos_left _ he).ne'
  have E : P.r^2+2*P.r*normalizedCorner e a*normalizedCorner e (a+b)+
      (normalizedCorner e a)^2+(normalizedCorner e (a+b))^2=1 := by
    have N : normalizedCorner e (a+b)=normalizedCorner e a+normalizedCorner e b := by
      simp [normalizedCorner,add_div]
    rw [N]
    linear_combination P.circle+P.high
  have D := den_dvd_of_high he E
  refine Nat.eq_of_factorization_eq P.r.den_ne_zero (pow_ne_zero _ (mul_ne_zero gn hn)) ?_
  intro p
  change P.r.den.factorization p = ((g*h)^2).factorization p
  rw [Nat.factorization_pow,Finsupp.smul_apply,Nat.factorization_mul gn hn,Finsupp.add_apply,nsmul_eq_mul]
  by_cases hp : p.Prime
  · by_cases pe : p∣e
    · have gf (d : ℤ) :
          (e.gcd d.natAbs).factorization p = if (p:ℤ)∣d then 1 else 0 := by
        by_cases pd : (p:ℤ)∣d
        · rw [if_pos pd]
          exact Nat.factorization_eq_one_of_squarefree (sf.squarefree_of_dvd (Nat.gcd_dvd_left ..))
            hp (Nat.dvd_gcd pe (Int.natCast_dvd.mp pd))
        · rw [if_neg pd]
          exact Nat.factorization_eq_zero_of_not_dvd
            (fun k => pd (Int.natCast_dvd.mpr (k.trans (Nat.gcd_dvd_right ..))))
      dsimp only [g,h]
      rw [gf,gf]
      have notBoth : ¬ ((p:ℤ)∣a ∧ (p:ℤ)∣a+b) := by
        rintro ⟨A,C⟩
        exact primitive_center_prime_not_dvd_both_offsets prim hp pe ⟨A,by simpa using dvd_sub C A⟩
      by_cases pa : (p:ℤ)∣a
      · have ns : ¬(p:ℤ)∣a+b := fun ps => notBoth ⟨pa,ps⟩
        have A := square_dvd_offset hp pe (show PositiveSquare ((e:ℤ)^2+a) from sq 0 0) pa
        simpa [pa,ns] using (balanced_den he sf hp pe A ns E)
      · by_cases ps : (p:ℤ)∣a+b
        · have C := square_dvd_offset hp pe
            (show PositiveSquare ((e:ℤ)^2+(a+b)) by simpa [grid,add_assoc] using sq 2 1) ps
          have flip : P.r^2+2*P.r*normalizedCorner e (a+b)*normalizedCorner e a+
              (normalizedCorner e (a+b))^2+(normalizedCorner e a)^2=1 := by
            linear_combination E
          simpa [pa,ps] using (balanced_den he sf hp pe C pa flip)
        · have mod4 := primitive_center_prime_mod_four hp pe prim sq
          have po : p≠2 := by omega
          have nd := regular_of_high_units he hp po pe P pos pa ps
          simp [pa,ps,Nat.factorization_eq_zero_of_not_dvd nd]
    · have R : ¬p∣P.r.den := fun H => pe (hp.dvd_of_dvd_pow (H.trans D))
      have G : ¬p∣g := fun h => pe (h.trans (Nat.gcd_dvd_left ..))
      have H : ¬p∣h := fun h => pe (h.trans (Nat.gcd_dvd_left ..))
      simp [Nat.factorization_eq_zero_of_not_dvd R,Nat.factorization_eq_zero_of_not_dvd G,
        Nat.factorization_eq_zero_of_not_dvd H]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

open OffsetDenominator.Profile

/-- Recover the slope denominator directly from the two doubled column
denominators recorded in the rank-three arithmetic test. -/
theorem mixed_slope_den_of_profile {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (P : PairData (normalizedCorner e a) (normalizedCorner e a+normalizedCorner e b)
      (normalizedCorner e b) (normalizedCorner e a-normalizedCorner e b))
    (pos : P.s=2*P.r^2-1) {σ : Equiv.Perm (Fin 4)}
    (T : ArithmeticTest e a b σ)
    (mixed : (σ.symm 2=0 ∧ σ.symm 3=2) ∨ (σ.symm 2=2 ∧ σ.symm 3=0)) :
    let D (j : Fin 4) := (normalizedCorner e (directions a b j)).den
    P.r.den = (e/(D (σ.symm 2)).sqrt * (e/(D (σ.symm 3)).sqrt))^2 := by
  let D (j : Fin 4) := (normalizedCorner e (directions a b j)).den
  change P.r.den = (e/(D (σ.symm 2)).sqrt * (e/(D (σ.symm 3)).sqrt))^2
  have recover (j : Fin 4) (v : D j=(e/offsetGCD e a b j)^2) :
      e/(D j).sqrt=offsetGCD e a b j := by
    let g := offsetGCD e a b j
    have gp : 0<g := Nat.gcd_pos_of_pos_left _ he
    have gd : g ∣ e := Nat.gcd_dvd_left ..
    rw [v,Nat.sqrt_eq']
    change e/(e/g)=g
    obtain ⟨k,E⟩ := gd
    have kp : 0<k := Nat.pos_of_ne_zero (fun Z => by simp [E,Z] at he)
    rw [E,Nat.mul_div_cancel_left _ gp,Nat.mul_div_cancel _ kp]
  unfold ArithmeticTest at T
  dsimp only at T
  have d2 : D (σ.symm 2)=(e/offsetGCD e a b (σ.symm 2))^2 := by simpa using T.2.1 2
  have d3 : D (σ.symm 3)=(e/offsetGCD e a b (σ.symm 3))^2 := by simpa using T.2.1 3
  rw [recover _ d2,recover _ d3]
  have E := mixed_slope_den he sf prim sq P pos
  rcases mixed with ⟨L,R⟩ | ⟨L,R⟩ <;> rw [L,R] <;> simpa [offsetGCD,directions,mul_comm] using E

#print axioms mixed_slope_den
#print axioms mixed_slope_den_of_profile
end MagicSquareCenter.SquarefreeDoublePair
