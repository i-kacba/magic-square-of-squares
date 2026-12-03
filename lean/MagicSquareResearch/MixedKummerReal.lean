import MagicSquareResearch.MixedKummerRealGeometry
import MagicSquareResearch.MixedDescentImage
import MagicSquareResearch.MixedQuarticOrderArithmetic

/-! Transport of the real sign to the global squareclass mask. -/
namespace MagicSquareCenter.MixedKummerReal

open Polynomial MixedQuarticOrder

noncomputable section

/-- The real embedding of the quartic field at the least branch root. -/
def lowerReal : K →+* ℝ :=
  AdjoinRoot.lift (Rat.castHom ℝ) t (by rw [poly_eval₂]; exact t_isolation.2.2)

@[simp] theorem lowerReal_theta : lowerReal theta=t := by
  unfold lowerReal theta
  simp only [AdjoinRoot.lift_root]

@[simp] theorem lowerReal_eta : lowerReal (etaAt theta)=etaAt t := by
  simp [etaAt,map_div₀,map_ofNat]

@[simp] theorem lowerReal_named_eta : lowerReal (MixedQuarticOrder.eta:K)=etaAt t := by
  rw [eta_formula]
  exact lowerReal_eta

/-- Over the quartic field this is `(-1)^deg(u) * u(theta)`. -/
def mumfordValue (u : ℚ[X]) : K :=
  (-1:K)^u.natDegree*AdjoinRoot.mk (poly ℚ) u

theorem mumfordValue_eq_aeval (u : ℚ[X]) :
    mumfordValue u=(-1:K)^u.natDegree*aeval theta u := by
  exact congrArg (fun z : K => (-1:K)^u.natDegree*z)
    (AdjoinRoot.aeval_eq (f:=poly ℚ) u).symm

theorem lowerReal_mumfordValue (u : ℚ[X]) :
    lowerReal (mumfordValue u)=(-1:ℝ)^u.natDegree*(u.map (Rat.castHom ℝ)).eval t := by
  simp only [mumfordValue,map_mul,map_pow,map_neg,map_one,eval_map]
  unfold lowerReal
  rw [AdjoinRoot.lift_mk]

/-- A nonzero rational polynomial of degree below four cannot vanish at
the chosen embedding of the quartic generator. -/
theorem avoids_t_of_degree_lt_four {u : ℚ[X]} (monic : u.Monic) (deg : u.natDegree<4) :
    (u.map (Rat.castHom ℝ)).eval t≠0 := by
  have E : AdjoinRoot.mk (poly ℚ) u≠0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt (poly_monic ℚ) monic.ne_zero (by rwa [poly_natDegree])
  rw [eval_map,←show lowerReal (AdjoinRoot.mk (poly ℚ) u)=u.eval₂ (Rat.castHom ℝ) t by
    unfold lowerReal
    simp only [AdjoinRoot.lift_mk]]
  exact fun H => E (lowerReal.injective (by simpa only [map_zero] using H))

private theorem map_curve (f : ℚ →+* ℝ) : (curve ℚ).map f=curve ℝ := by
  simp [curve,poly,map_ofNat]

theorem rational_mumford_value_pos {u v : ℚ[X]} (monic : u.Monic) (deg : u.natDegree≤2)
    (divides : u ∣ curve ℚ-v^2) : 0<lowerReal (mumfordValue u) := by
  let f := Rat.castHom ℝ
  obtain ⟨q,hq⟩ := divides
  have d : u.map f∣curve ℝ-(v.map f)^2 := by
    refine ⟨q.map f,?_⟩
    simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_curve] using
      congrArg (Polynomial.map f) hq
  have n : (u.map f).natDegree=u.natDegree := Polynomial.natDegree_map_eq_of_injective f.injective u
  have H := mumford_pos (monic.map f) d (avoids_t_of_degree_lt_four monic (by omega))
  rwa [n,←lowerReal_mumfordValue] at H

/-- The global generators have mask bits ordered as in `KummerData`.
The last generator is irrelevant whenever the last bit vanishes. -/
def maskRepresentative (last : K) (m : BitVec 4) : K :=
  (if m.getLsbD 0 then -1 else 1)*
  (if m.getLsbD 1 then theta else 1)*
  (if m.getLsbD 2 then (MixedQuarticOrder.eta:K) else 1)*
  (if m.getLsbD 3 then last else 1)

private theorem bits_agree_of_pos (a b : Bool) {z : ℝ} (hz : 0<z)
    (H : 0<(if a then (-1:ℝ) else 1)*(if b then t else 1)*z) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim ((not_lt_of_ge (mul_neg_of_neg_of_pos t_neg hz).le) (by simpa using H))
  · have H' : 0< -z := by simpa using H
    linarith only [H',hz]
  · rfl

private theorem realSign_of_pos {last : K} {m : BitVec 4} (endBit : m.getLsbD 3=false)
    (P : 0<lowerReal (maskRepresentative last m)) : m.getLsbD 0=m.getLsbD 1 := by
  have B : 0<(if m.getLsbD 2 then etaAt t else 1) := by
    split <;> first | exact eta_at_t_pos | norm_num
  have mapIf (bit : Bool) (x y : K) :
      lowerReal (if bit then x else y)=if bit then lowerReal x else lowerReal y := by
    cases bit <;> rfl
  apply bits_agree_of_pos _ _ B
  simpa only [maskRepresentative,endBit,Bool.false_eq_true,if_false,mul_one,map_mul,
    mapIf,map_one,map_neg,lowerReal_theta,lowerReal_named_eta] using P

/-- A real Mumford evaluation suffices after base change of the global
squareclass. The moved divisor may have any degree. -/
theorem realSign_of_real_squareclass {last : K} {m : BitVec 4} (endBit : m.getLsbD 3=false)
    {u v : ℝ[X]} (monic : u.Monic) (divides : u ∣ curve ℝ-v^2) (avoid : u.eval t≠0)
    {q : ℝ} (qn : q≠0)
    (repr : lowerReal (maskRepresentative last m)=((-1:ℝ)^u.natDegree*u.eval t)*q^2) :
    m.getLsbD 0=m.getLsbD 1 := by
  apply realSign_of_pos endBit
  rw [repr]
  exact mul_pos (mumford_pos monic divides avoid) (sq_pos_of_ne_zero qn)

/-- Positive evaluation survives multiplication by a nonzero square, so the
signs of the first two selected generators must cancel. -/
theorem realSign_of_squareclass {last : K} {m : BitVec 4} (endBit : m.getLsbD 3=false)
    {u v : ℚ[X]} (monic : u.Monic) (deg : u.natDegree≤2) (divides : u ∣ curve ℚ-v^2)
    {q : K} (qn : q≠0) (repr : maskRepresentative last m=mumfordValue u*q^2) :
    m.getLsbD 0=m.getLsbD 1 := by
  have qpos : 0<(lowerReal q)^2 :=
    sq_pos_of_ne_zero (fun H => qn (lowerReal.injective (by simpa only [map_zero] using H)))
  apply realSign_of_pos endBit
  rw [repr,map_mul,map_pow]
  exact mul_pos (rational_mumford_value_pos monic deg divides) qpos

/-- This conclusion is precisely the `realSign` field of
`MixedDescentImage.KummerData`. The input identifies the second Kummer
coordinate with the signed Mumford evaluation up to a nonzero square in
the quartic field, for classes whose last bit is zero. -/
theorem realSign_of_representatives {J : Type*} (mask : J → BitVec 4) (last : K)
    (rep : ∀ x, (mask x).getLsbD 3=false → ∃ (u v : ℚ[X]) (q : K),
      u.Monic ∧ u.natDegree≤2 ∧ u∣curve ℚ-v^2 ∧ q≠0 ∧
        maskRepresentative last (mask x)=mumfordValue u*q^2) :
    ∀ x, (mask x).getLsbD 3=false → (mask x).getLsbD 0=(mask x).getLsbD 1 := by
  intro x h
  obtain ⟨u,v,q,M,D,V,Q,E⟩ := rep x h
  exact realSign_of_squareclass h M D V Q E

#print axioms lowerReal
#print axioms avoids_t_of_degree_lt_four
#print axioms lowerReal_named_eta
#print axioms rational_mumford_value_pos
#print axioms realSign_of_real_squareclass
#print axioms realSign_of_representatives

end
end MagicSquareCenter.MixedKummerReal
