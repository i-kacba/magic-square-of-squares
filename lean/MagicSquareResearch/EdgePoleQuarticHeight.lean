import MagicSquareResearch.EdgePolePrimitiveEquivalence

/-! The integral coordinates of the upper cover give the complete denominator of v. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

private theorem complementary_squares {v z : ℚ} (h : z^2=625-v^2) : v.den=z.den := by
  have H := congrArg Rat.den h
  have eq : z.den^2=v.den^2 := by simpa using H
  exact ((Nat.pow_left_inj (by decide : 2≠0)).mp eq).symm

/-- The companion ordinate has the same reduced denominator as v. -/
theorem quartic_height {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) :
    let N := 1309*R.num^8-189*(R.den:ℤ)^8
    let m := 10*((R.den:ℤ)*R.num*S.num*U.num).natAbs^2
    v.den=m/m.gcd N.natAbs := by
  let D : ℤ := R.den
  let X : ℤ := D*R.num*S.num*U.num
  let N : ℤ := 1309*R.num^8-189*D^8
  let m : ℕ := 10*X.natAbs^2
  change v.den=m/m.gcd N.natAbs
  have tt := h.1
  have rn : R≠0 := by intro z; rw [ht,z] at tt; norm_num at tt
  have sn : S≠0 := by intro z; have H:=q.1; rw [z] at H; nlinarith [sq_nonneg (R^2)]
  have un : U≠0 := by intro z; have H:=q.2; rw [z] at H; nlinarith [sq_nonneg (R^2)]
  have eS : t+51=85*S^4 := by linear_combination ht+17*q.1
  have eU : t+4851=385*U^4 := by linear_combination ht+77*q.2
  have prod : 4*v^2*(t*(t+51)*(t+4851))=quartic t := by
    rw [←h.2.2.1,h.2.2.2.1]
    ring
  have E : 4*(t*(t+51)*(t+4851))*(625-v^2)=(t^2-247401)^2 := by
    unfold quartic at prod
    linear_combination -prod
  rw [eS,eU,ht] at E
  let z : ℚ := (1309*R^8-189)/(10*(R*S*U)^2)
  have circ : z^2=625-v^2 := by
    dsimp [z]
    field_simp [rn,sn,un]
    linear_combination -E/1713481
  have den := complementary_squares circ
  obtain ⟨ds,du⟩ := coupled_common_denominator q
  have d0 : (D:ℚ)≠0 := by dsimp [D]; exact_mod_cast R.den_ne_zero
  have r := R.num_div_den.symm
  have s := S.num_div_den.symm
  have u := U.num_div_den.symm
  rw [←ds] at s
  rw [←du] at u
  change R=(R.num:ℚ)/(D:ℚ) at r
  change S=(S.num:ℚ)/(D:ℚ) at s
  change U=(U.num:ℚ)/(D:ℚ) at u
  have n0 {b : ℚ} (bn : b≠0) (e : b=(b.num:ℚ)/(D:ℚ)) : (b.num:ℚ)≠0 := by
    intro zz
    exact bn (by simpa [zz] using e)
  have a0 := n0 rn r
  have b0 := n0 sn s
  have c0 := n0 un u
  have castm : (m:ℚ)=10*(D*R.num*S.num*U.num:ℤ)^2 := by
    have H : (m:ℤ)=10*X^2 := by simp [m]
    exact_mod_cast H
  have m0 : (m:ℚ)≠0 := by
    rw [castm]
    push_cast
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero d0 a0) b0) c0))
  have frac : z=Rat.divInt N (m:ℤ) := by
    rw [Rat.divInt_eq_div]
    change z=(N:ℚ)/(m:ℚ)
    rw [castm]
    dsimp [z,N]
    push_cast
    conv_lhs => rw [r,s,u]
    field_simp [d0,a0,b0,c0]
  rw [den,frac,Rat.divInt_ofNat,Rat.den_mkRat,if_neg (by exact_mod_cast m0 : m≠0)]

/-- The real interval on the cover gives three separate lower bounds in
the primitive integral coordinates. -/
theorem quartic_coordinate_sizes {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) :
    R.den<3*R.num.natAbs ∧ R.den<S.num.natAbs ∧ R.den<U.num.natAbs := by
  have bound (z : ℚ) (k : ℕ) (hk : 1<(k:ℚ)^4*z^4) : z.den<k*z.num.natAbs := by
    have B : 1<(k:ℚ)*|z| := by
      by_contra! ne
      have P := pow_le_pow_left₀ (show 0≤(k:ℚ)*|z| by positivity) ne 4
      rw [mul_pow,←abs_pow,abs_of_nonneg (show 0≤z^4 by positivity)] at P
      norm_num at P
      linarith
    have dpos : 0<(z.den:ℚ) := by exact_mod_cast z.den_pos
    have val := congrArg abs z.num_div_den
    rw [abs_div,abs_of_pos dpos] at val
    have eq : |(z.num:ℚ)|=(z.num.natAbs:ℚ) := by
      rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    rw [←val,eq,←mul_div_assoc] at B
    have L := (lt_div_iff₀ dpos).mp B
    exact_mod_cast (show (z.den:ℚ)<(k:ℚ)*z.num.natAbs by linarith)
  have low := h.1
  obtain ⟨ds,du⟩ := coupled_common_denominator q
  refine ⟨bound R 3 (by norm_num; linarith),?_,?_⟩
  · rw [ds]
    simpa using bound S 1 (by norm_num; linarith only [low,ht,q.1])
  · rw [du]
    simpa using bound U 1 (by norm_num; linarith only [low,ht,q.2])

#print axioms quartic_coordinate_sizes

#print axioms quartic_height
end MagicSquares.Witness.EdgeSieve
