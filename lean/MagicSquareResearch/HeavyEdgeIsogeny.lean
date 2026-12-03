import MagicSquareResearch.HeavyEdgeIsogenyDual
import MagicSquareResearch.SquarefreeDoublePairGeometry

/-! The 2-adic denominator measure excludes every split dual point. -/
namespace MagicSquareCenter.HeavyEdgeIsogeny

open MagicSquareSecant35 (v_sub_lt integral_square_unit)
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

private def shiftedDup (x : ℚ) := (x^2-1056)^2/(4*x*(x-32)*(x-33))

private theorem shift_dup {x : ℚ} (h : 0<x) :
    shiftedDup (x+33)=dup x+33 := by
  unfold shiftedDup dup
  rw [show x+33-32=x+1 by ring,show x+33-33=x by ring]
  field_simp [h.ne',show x+1≠0 by positivity,show x+33≠0 by positivity]
  ring

private theorem v32 : v₂ 32=5 := by decide +kernel
private theorem v33 : v₂ 33=0 := by decide +kernel
private theorem v1056 : v₂ 1056=5 := by decide +kernel

/-- Under doubling the negative 2-adic valuation of the shifted abscissa
strictly increases, even in the integral branch of the measure. -/
private theorem grows {x : ℚ} (large : 33<x) (S : IsSquare x) (Q : IsSquare (x-33)) :
    (-v₂ x).toNat < (-v₂ (shiftedDup x)).toNat := by
  have xp : 0<x := by linarith
  have hp : 0<x-32 := by linarith
  have qp : 0<x-33 := by linarith
  have hn : x^2-1056≠0 := (show 0<x^2-1056 by
    nlinarith only [large,sq_nonneg (x-33)]).ne'
  have denominator : 4*x*(x-32)*(x-33)≠0 := by positivity
  have form : v₂ (shiftedDup x) =
      2*v₂ (x^2-1056)-(2+v₂ x+v₂ (x-32)+v₂ (x-33)) := by
    rw [shiftedDup,padicValRat.div (pow_ne_zero _ hn) denominator,padicValRat.pow,
      padicValRat.mul (by positivity) qp.ne',padicValRat.mul (by positivity) hp.ne',
      padicValRat.mul (by decide : (4:ℚ)≠0) xp.ne',show v₂ 4=2 by decide +kernel]
    norm_num
  by_cases negative : v₂ x<0
  · have R := v_sub_lt hp.ne' xp.ne' (by decide : (32:ℚ)≠0) (by rw [v32]; omega)
    have T := v_sub_lt qp.ne' xp.ne' (by decide : (33:ℚ)≠0) (by rwa [v33])
    have N := v_sub_lt hn (pow_ne_zero 2 xp.ne') (by decide : (1056:ℚ)≠0)
      (by rw [padicValRat.pow,v1056]; norm_num; omega)
    rw [R,T,N,padicValRat.pow] at form
    norm_num at form
    omega
  · have unit := integral_square_unit 33 (by decide +kernel) S Q (le_of_not_gt negative)
    have R := v_sub_lt hp.ne' xp.ne' (by decide : (32:ℚ)≠0) (by rw [unit,v32]; decide)
    have N := v_sub_lt hn (pow_ne_zero 2 xp.ne') (by decide : (1056:ℚ)≠0)
      (by rw [padicValRat.pow,unit,v1056]; norm_num)
    have low := padicValRat.min_le_padicValRat_add (p:=2)
      (show x+ -(33:ℚ)≠0 by simpa only [←sub_eq_add_neg] using qp.ne')
    rw [padicValRat.neg,v33,unit,min_self,←sub_eq_add_neg] at low
    rw [R,N,padicValRat.pow,unit] at form
    norm_num at form
    omega

private def measure (x : ℚ) := (-v₂ (x+33)).toNat

theorem no_split (x : ℚ) : ¬Split x := by
  intro H
  let P (n : ℕ) := ∃ x : ℚ, Split x ∧ measure x=n
  have ex : ∃ n, P n := ⟨_,x,H,rfl⟩
  classical
  obtain ⟨u,hu,eq⟩ := Nat.find_spec ex
  obtain ⟨w,hw,hdup⟩ := split_halves hu
  have smaller := grows (x:=w+33) (by have := hw.1; linarith)
    hw.2.2.2 (by simpa using hw.2.1)
  rw [shift_dup hw.1,hdup] at smaller
  change measure w < measure u at smaller
  rw [eq] at smaller
  exact Nat.not_lt_of_ge (Nat.find_min' ex ⟨w,hw,rfl⟩) smaller

theorem dual_y_eq_zero {x y : ℚ} (H : OnDual x y) : y=0 := by
  by_contra hy
  obtain ⟨z,Z,_⟩ := split_representative H hy
  exact no_split z Z

/-- The only affine rational abscissa on the original curve is zero. -/
theorem original_x_eq_zero {x y : ℚ} (H : OnOriginal x y) : x=0 := by
  by_contra hx
  obtain ⟨s,hs⟩ := (original_square hx H).exists_sq
  have sn : s≠0 := fun h => hx (by simp [hs,h])
  let u := (y/x)^2
  have eq : u=x-17+64/x := by
    calc u=y^2/x^2 := by dsimp [u]; rw [div_pow]
         _=(x^3-17*x^2+64*x)/x^2 := by rw [show y^2=x^3-17*x^2+64*x from H]
         _=x-17+64/x := by field_simp [hx]
  have R : u+1=(s-8/s)^2 := by rw [eq,hs]; field_simp [sn]; ring
  have T : u+33=(s+8/s)^2 := by rw [eq,hs]; field_simp [sn]; ring
  have un : u≠0 := by
    intro E
    have Q : IsSquare (33:ℚ) := (isSquare_iff_exists_sq _).mpr ⟨s+8/s,by simpa [E] using T⟩
    exact (show ¬IsSquare (33:ℕ) by decide +kernel) (Rat.isSquare_natCast_iff.mp Q)
  exact no_split u ⟨lt_of_le_of_ne (sq_nonneg _) un.symm,
    (isSquare_iff_exists_sq _).mpr ⟨y/x,rfl⟩,
    (isSquare_iff_exists_sq _).mpr ⟨s-8/s,R⟩,
    (isSquare_iff_exists_sq _).mpr ⟨s+8/s,T⟩⟩

theorem no_edge_parameters {r t z : ℚ} (tn : t≠0) (circle : r^2+t^2=1)
    (Q : z^2=16*r^4-15*r^2+3) : False := by
  have T : z^2=16*t^4-17*t^2+4 := by
    linear_combination Q+(16*(r^2-t^2)+1)*circle
  have E : OnOriginal (16*t^2) (16*t*z) := by
    unfold OnOriginal
    linear_combination (256*t^2)*T
  exact (mul_ne_zero (by decide) (pow_ne_zero 2 tn)) (original_x_eq_zero E)

/-- The square produced by the actual doubled-edge geometry is impossible. -/
theorem doubled_edges_excluded {a b : ℚ} (sum : a+b≠0) (difference : a-b≠0)
    (P : SquarefreeDoublePair.PairData (a+b) (a-b) a b) : False := by
  obtain ⟨z,Z⟩ := (SquarefreeDoublePair.edges_square sum difference P).exists_sq
  exact no_edge_parameters P.tne P.circle Z.symm

#print axioms no_split
#print axioms dual_y_eq_zero
#print axioms original_x_eq_zero
#print axioms no_edge_parameters
#print axioms doubled_edges_excluded
end MagicSquareCenter.HeavyEdgeIsogeny
