import MagicSquareResearch.MixedDyadicIndex
import MagicSquareResearch.MixedDyadicDivisorsFields

/-! Degree at most two cuts the monic divisors of the quintic down to four. -/
namespace MagicSquareCenter.MixedDyadicIndex

open Polynomial MixedDyadicDivisors
noncomputable section

private theorem divisor_choice {A B : Q[X]} (irr : Irreducible B) (h : A ∣ B) :
    ∃ b : Bool, Associated A (if b then B else 1) := by
  obtain ⟨C, hC⟩ := h
  rcases irr.isUnit_or_isUnit hC with ha | hc
  · exact ⟨false, associated_one_iff_isUnit.mpr ha⟩
  · refine ⟨true,hc.unit,?_⟩
    change A * (hc.unit : Q[X]) = B
    simpa only [hc.unit_spec] using hC.symm

private theorem reduced_divisor (f : Factors) {U : Q[X]} (hm : U.Monic)
    (deg : U.natDegree ≤ 2) (dvd : U ∣ curve (X : Q[X])) :
    U = 1 ∨ U = X ∨ U = f.F ∨ U = f.G := by
  have D : U ∣ (X*f.F)*f.G := by simpa only [curve, ← f.product, mul_assoc] using dvd
  obtain ⟨A,C,hA,hC,hU⟩ := exists_dvd_and_dvd_of_dvd_mul D
  obtain ⟨B,E,hB,hE,eA⟩ := exists_dvd_and_dvd_of_dvd_mul hA
  obtain ⟨i,hi⟩ := divisor_choice irreducible_X hB
  obtain ⟨j,hj⟩ := divisor_choice f.irreducible_F hE
  obtain ⟨k,hk⟩ := divisor_choice f.irreducible_G hC
  have mf : f.F.Monic := (quad_monic_degree _ _).1
  have mg : f.G.Monic := (quad_monic_degree _ _).1
  have df : f.F.natDegree = 2 := natDegree_eq_of_degree_eq_some (quad_monic_degree _ _).2
  have dg : f.G.natDegree = 2 := natDegree_eq_of_degree_eq_some (quad_monic_degree _ _).2
  have mx : (if i then (X : Q[X]) else 1).Monic := by cases i; exact monic_one; exact monic_X
  have my : (if j then f.F else 1).Monic := by cases j; exact monic_one; exact mf
  have mz : (if k then f.G else 1).Monic := by cases k; exact monic_one; exact mg
  have eq : U = (if i then X else 1) * (if j then f.F else 1) * (if k then f.G else 1) := by
    apply eq_of_monic_of_associated hm ((mx.mul my).mul mz)
    rw [hU,eA]
    exact (hi.mul_mul hj).mul_mul hk
  rw [eq, (mx.mul my).natDegree_mul mz, mx.natDegree_mul my] at deg
  rw [eq]
  cases i <;> cases j <;> cases k <;> norm_num [df,dg] at deg
  all_goals simp

/-- Fixed reduced charts under Mumford negation `(U,V) ↦ (U,-V)`.
The neutral chart is `(1,0)`. The chart `(X,0)` is the branch at zero. -/
theorem reduced_two_torsion_iff (f : Factors) {U V : Q[X]} :
    (Mumford U V ∧ V = -V) ↔ V = 0 ∧ (U = 1 ∨ U = X ∨ U = f.F ∨ U = f.G) := by
  constructor
  · rintro ⟨m,hv⟩
    have e : (2 : Q[X])*V = 0 := by linear_combination hv
    have z := (mul_eq_zero.mp e).resolve_left (by norm_num)
    refine ⟨z, reduced_divisor f m.1 ?_ ?_⟩
    · exact natDegree_le_of_degree_le m.2.1
    · have h := m.2.2.2
      simpa only [z,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub,dvd_neg] using h
  · rintro ⟨rfl,rfl | rfl | rfl | rfl⟩
    · simp [Mumford]
    · exact ⟨by simpa only [map_zero,sub_zero] using zero_divisor, neg_zero.symm⟩
    · exact ⟨f.weierstrass_divisor, neg_zero.symm⟩
    · have m := quad_monic_degree (PadicInt.Coe.ringHom f.c) (PadicInt.Coe.ringHom f.d)
      refine ⟨⟨m.1,m.2.le,?_,⟨-X*f.F,?_⟩⟩,neg_zero.symm⟩
      · change (0 : Q[X]).degree < (quad _ _).degree
        rw [m.2,degree_zero]
        decide
      · rw [curve,← f.product]
        ring

/-- The charts of the four possible reduced 2-torsion representatives. -/
def torsionPairs (f : Factors) : Fin 4 → Q[X] × Q[X] :=
  ![(1,0), (X,0), (f.F,0), (f.G,0)]

/-- An injective reduced representation compatible with negation bounds
the actual 2-torsion, independently of the local analytic structure. -/
theorem torsion_card_le_four {J : Type*} [AddCommGroup J] (f : Factors)
    (rep : J → Q[X] × Q[X]) (inj : Function.Injective rep)
    (reduced : ∀ x, Mumford (rep x).1 (rep x).2)
    (negation : ∀ x, (rep (-x)).2 = -(rep x).2) :
    Finite (double J).ker ∧ Nat.card (double J).ker ≤ 4 := by
  classical
  have cover (x : (double J).ker) : ∃ i : Fin 4, torsionPairs f i = rep x := by
    have hx : (x : J) + (x : J) = 0 := by
      have h := AddMonoidHom.mem_ker.mp x.property
      change 2 • (x : J) = 0 at h
      simpa only [two_nsmul] using h
    have neg : -(x : J) = (x : J) := by
      calc
        _ = -(x : J) + ((x : J) + (x : J)) := by rw [hx,add_zero]
        _ = _ := by abel
    have ordinates := negation (x : J)
    rw [neg] at ordinates
    obtain ⟨hv, hu | hu | hu | hu⟩ := (reduced_two_torsion_iff f).mp ⟨reduced x,ordinates⟩
    · exact ⟨0,Prod.ext hu.symm hv.symm⟩
    · exact ⟨1,Prod.ext hu.symm hv.symm⟩
    · exact ⟨2,Prod.ext hu.symm hv.symm⟩
    · exact ⟨3,Prod.ext hu.symm hv.symm⟩
  let code (x : (double J).ker) : Fin 4 := (cover x).choose
  have sound (x : (double J).ker) : torsionPairs f (code x) = rep x := (cover x).choose_spec
  have injective : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    apply inj
    rw [← sound x, ← sound y, h]
  exact ⟨Finite.of_injective code injective,
    by simpa using Nat.card_le_card_of_injective code injective⟩

#print axioms reduced_two_torsion_iff
#print axioms torsion_card_le_four

end
end MagicSquareCenter.MixedDyadicIndex

