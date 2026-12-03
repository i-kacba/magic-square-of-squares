import MagicSquareResearch.MixedAbelSpecializationCharts
import Mathlib.RingTheory.Ideal.Colon

/-! Primitive companion ideals for integral Mumford charts at the good prime. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedCantorLog
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
private abbrev inc : O →+* K := PadicInt.Coe.ringHom

private theorem modelPolynomial_derivative {R : Type*} [CommRing R] :
    (modelPolynomial R).derivative = C 5*(X:R[X])^4-C 64*X^3+C 378*X^2+C 160*X+1 := by
  unfold modelPolynomial
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
    derivative_C, zero_mul, zero_add, mul_one]
  simp only [map_ofNat,map_natCast]
  ring

private theorem model_coprime {R : Type*} [CommRing R] (unit : IsUnit (909312 : R)) :
    IsCoprime (modelPolynomial R) (modelPolynomial R).derivative := by
  let A : R[X] := poly [-292542269,-702972495,118949625,-9288125]
  let B : R[X] := poly [909312,147052349,234258239,-29734325,1857625]
  have E : A*modelPolynomial R+B*(modelPolynomial R).derivative=C 909312 := by
    rw [modelPolynomial_derivative]
    unfold modelPolynomial A B
    simp only [poly,map_ofNat,map_neg]
    ring
  obtain ⟨u,hu⟩ := unit
  let c : R[X] := C (↑u⁻¹ : R)
  refine ⟨c*A,c*B,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,E,←hu]
  simp [c,←map_mul]

/-- The two conjugate integral chart ideals multiply to the principal ideal
of the abscissa. This works over the valuation ring, so it certifies the
saturation used by specialization. -/
theorem chart_companion {R : Type*} [CommRing R] (two : IsUnit (2 : R))
    (good : IsUnit (909312 : R)) {u v : R[X]} (valid : u ∣ modelPolynomial R-v^2) :
    chartIdeal u v * chartIdeal u (-v) = Ideal.span {base u} := by
  obtain ⟨q,hq⟩ := valid
  let a := base u
  let b := Y-base v
  let c := Y+base v
  have E : b*c = a*base q := by
    calc
      _ = Y*Y-(base v)^2 := by dsimp [b,c]; ring
      _ = base (modelPolynomial R-v^2) := by
        rw [map_sub,map_pow,show (Y : Coordinate R)*Y = base (modelPolynomial R) from
          QuadraticAlgebra.omega_mul_omega_eq_mk]
      _ = _ := by
        change base (modelPolynomial R-v^2) = base u * base q
        rw [hq,map_mul]
  change Ideal.span {a,b} * Ideal.span {a,Y-base (-v)} = _
  rw [map_neg,sub_neg_eq_add]
  change Ideal.span {a,b} * Ideal.span {a,c} = Ideal.span {a}
  let I : Ideal (Coordinate R) := Ideal.span {a,b} * Ideal.span {a,c}
  have ab : a∈(Ideal.span {a,b} : Ideal (Coordinate R)) := Ideal.subset_span (by simp)
  have ac : a∈(Ideal.span {a,c} : Ideal (Coordinate R)) := Ideal.subset_span (by simp)
  have bm : b∈(Ideal.span {a,b} : Ideal (Coordinate R)) := Ideal.subset_span (by simp)
  have cm : c∈(Ideal.span {a,c} : Ideal (Coordinate R)) := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · exact Ideal.mem_span_singleton.mpr ⟨_,E⟩
  · let T : Ideal (Coordinate R) := Submodule.colon I {a}
    have push {z : Coordinate R} : z*a∈I → z∈T := Submodule.mem_colon_singleton.mpr
    have hu : a∈T := push (Ideal.mul_mem_mul ab ac)
    have hb : b∈T := push (Ideal.mul_mem_mul bm ac)
    have hc : c∈T := push (by simpa only [mul_comm c a] using Ideal.mul_mem_mul ab cm)
    have hqT : base q∈T := push (by rw [mul_comm,←E]; exact Ideal.mul_mem_mul bm cm)
    have twice : (2 : Coordinate R)*base v=c-b := by dsimp [c,b]; ring
    have U : IsUnit (2 : Coordinate R) := by simpa only [RingHom.comp_apply,map_ofNat] using two.map (base.comp C)
    have hv : base v∈T := (T.unit_mul_mem_iff_mem U).mp (by rw [twice]; exact T.sub_mem hc hb)
    have ge : modelPolynomial R=v*v+q*u := by linear_combination hq
    have gd : (modelPolynomial R).derivative=(v.derivative+v.derivative)*v+
        q.derivative*u+u.derivative*q := by
      simp only [ge,derivative_add,derivative_mul]
      ring
    have ga : base (modelPolynomial R)∈T := by
      simp only [ge,map_add,map_mul]
      exact T.add_mem (T.mul_mem_left _ hv) (T.mul_mem_left _ hu)
    have gb : base (modelPolynomial R).derivative∈T := by
      simp only [gd,map_add,map_mul]
      exact T.add_mem (T.add_mem (T.mul_mem_left _ hv) (T.mul_mem_left _ hu)) (T.mul_mem_left _ hqT)
    obtain ⟨s,t,B⟩ := model_coprime good
    have M := congrArg (base : R[X] →+* Coordinate R) B
    rw [map_add,map_mul,map_mul,map_one] at M
    have one : (1 : Coordinate R) ∈ T := M ▸ T.add_mem (T.mul_mem_left _ ga) (T.mul_mem_left _ gb)
    apply (Ideal.span_singleton_le_iff_mem I).mpr
    simpa only [T,Submodule.mem_colon_singleton,smul_eq_mul,one_mul] using one

/-- The special quintic is coprime to its derivative at seven. -/
theorem special_coprime_derivative :
    IsCoprime (modelPolynomial (ZMod 7)) (modelPolynomial (ZMod 7)).derivative :=
  model_coprime (isUnit_iff_ne_zero.mpr (by decide : (909312 : ZMod 7) ≠ 0))

private theorem padic_two : IsUnit (2 : O) := PadicInt.isUnit_iff.mpr
  (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 2))

private theorem padic_good : IsUnit (909312 : O) := PadicInt.isUnit_iff.mpr
  (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 909312))

theorem liftedChart_companion {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂) (valid : Valid A) :
    let u : O[X] := poly [P.a,P.b,1]
    let v : O[X] := poly [P.c,P.d]
    liftedChart P * chartIdeal u (-v) = Ideal.span {base u} ∧ reduction (base u) ≠ 0 := by
  dsimp only
  let u : O[X] := poly [P.a,P.b,1]
  let v : O[X] := poly [P.c,P.d]
  have uQ : u.map inc = A.u.map (Rat.castHom K) := by
    rw [P.u_chart]
    simp [u,map_poly]
    rfl
  have vQ : v.map inc = A.v.map (Rat.castHom K) := by
    rw [P.v_chart]
    simp [v,map_poly]
    rfl
  have mono : u.Monic := by
    apply (show Function.Injective inc from fun _ _ e => Subtype.ext e).monic_map_iff.mpr
    rw [uQ]
    exact valid.1.map _
  have g : curve.map (Rat.castHom K) = modelPolynomial K := by
    rw [show curve = modelPolynomial ℚ by unfold modelPolynomial; polynomial_identity, map_modelPolynomial]
  have dv : u ∣ modelPolynomial O-v^2 := by
    apply (Polynomial.map_dvd_map inc (fun _ _ h => Subtype.ext h) mono).mp
    rw [uQ,Polynomial.map_sub,Polynomial.map_pow,map_modelPolynomial,vQ,←g,←Polynomial.map_pow,
      ←Polynomial.map_sub]
    exact Polynomial.map_dvd _ valid.2.2.2.2
  refine ⟨chart_companion padic_two padic_good dv,?_⟩
  intro h
  have x := congrArg QuadraticAlgebra.re h
  change u.map residue7 = 0 at x
  exact (mono.map residue7).ne_zero x

#print axioms special_coprime_derivative
#print axioms chart_companion
#print axioms liftedChart_companion

end
end MagicSquareCenter.MixedAbelSpecialization

