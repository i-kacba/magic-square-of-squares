import MagicSquareResearch.Smooth235
import MagicSquareResearch.OffsetBound
import MagicSquareResearch.CenterPrimeSupport
import MagicSquareResearch.AllScalesPhaseNormalize
import MagicSquareResearch.CenterSmallPrimeGrid
import MagicSquareResearch.OffsetProductOverlapValuations

/-! Prime support of a pair of denominator directions and the 2,3,5 numerator bound. -/

namespace MagicSquareSmoothOffset

open MagicSquareCenter MagicSquareCorner Classical

private theorem primitive_denominator_prime_support {e : ℕ} {a b : ℤ} {i j : Fin 4}
    (he : 0<e) (ij : i≠j) (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ r s, PositiveSquare (grid ((e:ℤ)^2) a b r s)) :
    let w := fun k => |normalizedCorner e (directions a b k)|
    (w i).den.primeFactors ∪ (w j).den.primeFactors = e.primeFactors := by
  intro w
  let M := (w i).den
  let N := (w j).den
  have H : e^2=M.lcm N := by
    simpa only [M,N,w,Rat.den_abs_eq_den] using
      MagicSquareOffsetBound.center_sq_lcm_any_pair he ij prim sq
  change M.primeFactors ∪ N.primeFactors = e.primeFactors
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors]
  constructor
  · intro hm
    have h (pp : p.Prime) (pd : p∣M.lcm N) : p.Prime ∧ p∣e ∧ e≠0 := by
      refine ⟨pp,pp.dvd_of_dvd_pow (n:=2) ?_,he.ne'⟩
      rwa [H]
    rcases hm with ⟨pp,pd,_⟩|⟨pp,pd,_⟩
    · exact h pp (pd.trans (Nat.dvd_lcm_left _ _))
    · exact h pp (pd.trans (Nat.dvd_lcm_right _ _))
  · rintro ⟨pp,pd,_⟩
    have hm : p∣M.lcm N := by
      rw [←H]
      exact pd.trans (dvd_pow_self _ (by decide : 2≠0))
    rcases pp.dvd_mul.mp (hm.trans (Nat.lcm_dvd_mul _ _)) with h|h
    · exact Or.inl ⟨pp,h,(w i).den_nz⟩
    · exact Or.inr ⟨pp,h,(w j).den_nz⟩

/-- On a grid at any scale, the union of the two reduced denominator
supports is the set of prime divisors of the primitive center root. -/
theorem denominator_prime_support_of_grid {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ r s, PositiveSquare (grid ((e:ℤ)^2) a b r s)) :
    let w := fun k => |normalizedCorner e (directions a b k)|
    ∃ d : ℕ, d∣e ∧ 3≤d.primeFactors.card ∧
      ∀ i j : Fin 4, i≠j → (w i).den.primeFactors ∪ (w j).den.primeFactors = d.primeFactors := by
  intro w
  obtain ⟨d,k,u,v,root,dp,di,ds,prim,scale⟩ := primitive_grid_factor he inj sq
  have C : (e:ℤ)^2 = (k:ℤ)^2*(d:ℤ)^2 := scale 1 1
  have A : a=(k:ℤ)^2*u := by
    have H := scale 0 0
    change (e:ℤ)^2+a=(k:ℤ)^2*((d:ℤ)^2+u) at H
    linear_combination H-C
  have B : b=(k:ℤ)^2*v := by
    have H := scale 0 2
    change (e:ℤ)^2+b=(k:ℤ)^2*((d:ℤ)^2+v) at H
    linear_combination H-C
  have off (j : Fin 4) : directions a b j=(k:ℤ)^2*directions u v j := by
    fin_cases j <;> simp [directions,A,B] <;> ring
  have k0 : k≠0 := fun h => he.ne' (by simp [root,h])
  have kq : (k:ℚ)≠0 := by exact_mod_cast k0
  have inv (j : Fin 4) : w j=|normalizedCorner d (directions u v j)| := by
    dsimp only [w]
    rw [normalizedCorner,normalizedCorner,off j,root.trans (Nat.mul_comm d k)]
    push_cast
    rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 kq)]
  have split := (center_prime_support (show AdmissibleCenter d from ⟨u,v,dp,di,ds⟩)).1
  have incl : (splitPrimeFactors d).toFinset ⊆ d.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
      (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
  refine ⟨d,root ▸ dvd_mul_right d k,split.trans (Finset.card_le_card incl),?_⟩
  intro i j ij
  rw [inv i,inv j]
  exact primitive_denominator_prime_support dp ij prim ds

private theorem normalized_positive_square {e : ℕ} {t : ℤ} (he : 0<e)
    (h : PositiveSquare ((e:ℤ)^2+t)) : PosSq (1+normalizedCorner e t) := by
  obtain ⟨hp,r,hr⟩ := h
  have ep : 0<(e:ℚ)^2 := by positivity
  have pos : 0<(e:ℚ)^2+t := by exact_mod_cast hp
  have eq : (e:ℚ)^2+t=(r:ℚ)^2 := by exact_mod_cast hr
  have frac : 1+normalizedCorner e t = ((e:ℚ)^2+t)/(e:ℚ)^2 := by
    unfold normalizedCorner
    field_simp
  rw [frac]
  exact ⟨div_pos pos ep,⟨(r:ℚ)/e, by rw [eq,←pow_two,div_pow]⟩⟩

private theorem absolute_offset_conditions {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ r s, PositiveSquare (grid ((e:ℤ)^2) a b r s)) (k : Fin 4) :
    let w := |normalizedCorner e (directions a b k)|
    0<w ∧ w<1 ∧ IsSquare (1+w) ∧ IsSquare (1-w) := by
  intro w
  let z := normalizedCorner e (directions a b k)
  obtain ⟨hp,hm⟩ := PrimeSlopes.integer_grid_pair sq k
  have P : PosSq (1+z) := normalized_positive_square he hp
  have M : PosSq (1-z) := by
    have H := normalized_positive_square (t:=-directions a b k) he (by simpa only [←sub_eq_add_neg] using hm)
    simpa only [z,normalizedCorner,Int.cast_neg,neg_div,←sub_eq_add_neg] using H
  have nz : z≠0 := by
    have d := OffsetProductOverlap.direction_ne_zero inj k
    unfold z normalizedCorner
    exact div_ne_zero (by exact_mod_cast d) (by positivity)
  have both : PosSq (1+w) ∧ PosSq (1-w) := by
    change PosSq (1+|z|) ∧ PosSq (1-|z|)
    rcases le_total 0 z with h|h
    · simpa only [abs_of_nonneg h] using And.intro P M
    · simpa only [abs_of_nonpos h,←sub_eq_add_neg,sub_neg_eq_add] using And.intro M P
  exact ⟨abs_pos.mpr nz,by linarith only [both.2.1],both.1.2,both.2.2⟩

private theorem smooth_denominator_card {w : ℚ} (w0 : 0<w) (w1 : w<1)
    (hp : IsSquare (1+w)) (hm : IsSquare (1-w)) (hs : Smooth235 w.num.natAbs) :
    w.den.primeFactors.card = 1 := by
  have one (q : ℚ) (p : ℕ) (pq : q.den=p^2) (pp : p.Prime) : q.den.primeFactors.card=1 := by
    rw [pq,Nat.primeFactors_prime_pow (by decide : 2≠0) pp]
    simp
  rcases smooth235_offset_cases w0 w1 hp hm hs with rfl|rfl|rfl|rfl
  · exact one _ 5 (by decide +kernel) (by decide)
  · exact one _ 17 (by decide +kernel) (by decide)
  · exact one _ 13 (by decide +kernel) (by decide)
  · exact one _ 41 (by decide +kernel) (by decide)

private theorem three_numerators_of_grid {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ r s, PositiveSquare (grid ((e:ℤ)^2) a b r s)) :
    let w := fun k => |normalizedCorner e (directions a b k)|
    3 ≤ (Finset.univ.filter fun k : Fin 4 =>
      ∃ p : ℕ, p.Prime ∧ 7≤p ∧ p∣(w k).num.natAbs).card := by
  intro w
  let good (k : Fin 4) := ∃ p : ℕ, p.Prime ∧ 7≤p ∧ p∣(w k).num.natAbs
  obtain ⟨d,_,lo,support⟩ := denominator_prime_support_of_grid he inj sq
  have small (k : Fin 4) (bad : ¬good k) : (w k).den.primeFactors.card=1 := by
    obtain ⟨w0,w1,P,M⟩ := absolute_offset_conditions he inj sq k
    apply smooth_denominator_card w0 w1 P M
    intro p pp pd
    have pl : p<7 := lt_of_not_ge (fun h => bad ⟨p,pp,h,pd⟩)
    have p4 : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ pp)
    have p6 : p≠6 := fun h => (by decide : ¬Nat.Prime 6) (h ▸ pp)
    have p2 := pp.two_le
    omega
  have atMost : (Finset.univ.filter fun k => ¬good k).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have si := small i (Finset.mem_filter.mp hi).2
    have sj := small j (Finset.mem_filter.mp hj).2
    have U := Finset.card_union_le (w i).den.primeFactors (w j).den.primeFactors
    rw [support i j ne,si,sj] at U
    omega
  have total : (Finset.univ.filter good).card +
      (Finset.univ.filter fun k => ¬good k).card=4 := by
    simpa using Finset.card_filter_add_card_filter_not (s:=Finset.univ) good
  change 3≤(Finset.univ.filter good).card
  omega

/-- At least three of the four reduced absolute offsets of the original
magic square have a numerator prime of at least seven. -/
theorem three_offset_numerators_with_prime_ge_seven
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ r c, PositiveSquare (g r c)) :
    let w := fun k => |normalizedCorner e (directions (g 0 0-g 1 1) (g 0 2-g 1 1) k)|
    3 ≤ (Finset.univ.filter fun k : Fin 4 =>
      ∃ p : ℕ, p.Prime ∧ 7≤p ∧ p∣(w k).num.natAbs).card := by
  obtain ⟨he,eq⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  exact three_numerators_of_grid he (eq ▸ distinct) (eq ▸ sq)

#print axioms denominator_prime_support_of_grid
#print axioms three_offset_numerators_with_prime_ge_seven

end MagicSquareSmoothOffset
