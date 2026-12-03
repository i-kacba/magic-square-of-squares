import MagicSquareResearch.MixedDyadicDivisors

/-! Exact dyadic factorization matching the labeled quadratics of the certificate. -/
namespace MagicSquareCenter.MixedDyadicDivisors
open Polynomial
noncomputable section

private def resolvent {A : Type*} [CommRing A] (b : A) :=
  b^6-126*b^5-1281*b^4-6404*b^3-1281*b^2-126*b+1

/-- Scalar factor Hensel certificate, with the constant coefficient of F fixed modulo 2²⁰. -/
private theorem lift_constant : ∃ t : O, resolvent (959929+1048576*t)=0 := by
  let W : O[X] := 4951760157141521099596496896*X^6+27198224195030612386730999808*X^5+
    62245829047413641871039135744*X^4+75976396180437252599363665920*X^3+
    52163851532773032150469509120*X^2+19101142228198695176607363027*X+
    2914323676682590990223386551
  obtain ⟨t,Z,_⟩ := lift_one W (by norm_num [W,map_ofNat]; decide)
    (by norm_num [W,derivative_mul,derivative_pow,map_ofNat]; decide)
  refine ⟨t,?_⟩
  have E := Z
  simp [W] at E
  unfold resolvent
  linear_combination 268435456*E

private theorem odd_unit (x : O) : IsUnit (1+2*x) := by
  have r : red (1+2*x)≠0 := by
    have H : red 2=0 := by rw [map_ofNat]; decide
    simp [map_add,map_mul,H]
  by_contra nu
  apply r
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal]
  exact nu

/-- Integral congruences fix the labeling used in the dyadic certificate. -/
structure Factors where
  a : O
  b : O
  c : O
  d : O
  cubic : a+c= -16
  quadratic : b+d+a*c=126
  linear : a*d+b*c=80
  constant : b*d=1
  nearA : ∃ q : O, a=193142+65536*q
  nearB : ∃ q : O, b=959929+1048576*q
  nearC : ∃ q : O, c=855418+65536*q
  nearD : ∃ q : O, d=774281+1048576*q

theorem exact_factors : Nonempty Factors := by
  obtain ⟨t,H⟩ := lift_constant
  let b := 959929+1048576*t
  let δ := 1-b^2
  let Δ := -68719476736*t^2-125819813888*t-57591480315
  let B := 202540843008*t^2+370835931644*t+169742662956
  let M := -774281*t-708823
  have Hb : IsUnit b := by
    convert odd_unit (479964+524288*t) using 1; dsimp [b]; ring
  have HΔ : IsUnit Δ := by
    convert odd_unit (-34359738368*t^2-62909906944*t-28795740158) using 1; dsimp [Δ]; ring
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp Hb
  obtain ⟨j,hj⟩ := isUnit_iff_exists_inv.mp HΔ
  have δeq : δ=16*Δ := by dsimp [δ,b,Δ]; ring
  have Beq : b*(80+16*b)-193142*δ=1048576*B := by dsimp [b,δ,B]; ring
  have Meq : 1-774281*b=1048576*M := by dsimp [b,M]; ring
  let a := 193142+65536*(B*j)
  let c := -16-a
  have A : a*δ=b*(80+16*b) := by
    dsimp [a]
    linear_combination -Beq + (65536*B*j)*δeq + (1048576*B)*hj
  have Dnz : δ≠0 := by rw [δeq]; exact mul_ne_zero (by norm_num) HΔ.ne_zero
  have co2 : b+d+a*c=126 := by
    apply sub_eq_zero.mp
    apply (mul_left_cancel₀ (mul_ne_zero Hb.ne_zero (pow_ne_zero 2 Dnz)))
    rw [mul_zero]
    calc
      b*δ^2*(b+d+a*c-126) =
          (b^2+b*d-126*b)*δ^2+b*(a*δ)*(-16*δ-a*δ) := by dsimp [c]; ring
      _ = resolvent b := by rw [A,hd]; dsimp [δ,resolvent]; ring
      _ = 0 := H
  have co1 : a*d+b*c=80 := by
    apply sub_eq_zero.mp
    apply (mul_left_cancel₀ Hb.ne_zero)
    rw [mul_zero]
    calc
      b*(a*d+b*c-80) = a*(b*d)+a*(δ-1)-b*(80+16*b) := by dsimp [c,δ]; ring
      _ = 0 := by rw [hd]; linear_combination A
  refine ⟨⟨a,b,c,d,by dsimp [c]; ring,co2,co1,hd,⟨_,rfl⟩,⟨t,rfl⟩,?_,?_⟩⟩
  · exact ⟨-16-B*j,by dsimp [c,a]; ring⟩
  · exact ⟨M*d,by linear_combination d*Meq + (774281:O)*hd⟩

def Factors.F (f : Factors) : Q[X] := quad (PadicInt.Coe.ringHom f.a) (PadicInt.Coe.ringHom f.b)
def Factors.G (f : Factors) : Q[X] := quad (PadicInt.Coe.ringHom f.c) (PadicInt.Coe.ringHom f.d)

theorem Factors.product (f : Factors) : f.F*f.G=quartic X := by
  let φ : O →+* Q[X] := C.comp PadicInt.Coe.ringHom
  have h3 := congrArg φ f.cubic
  have h2 := congrArg φ f.quadratic
  have h1 := congrArg φ f.linear
  have h0 := congrArg φ f.constant
  simp only [map_add,map_mul,map_neg,map_one,map_ofNat] at h3 h2 h1 h0
  change (X^2+(φ f.a*X+φ f.b))*(X^2+(φ f.c*X+φ f.d))=quartic X
  unfold quartic
  linear_combination X^3*h3 + X^2*h2 + X*h1 + h0

theorem Factors.weierstrass_divisor (f : Factors) : Mumford f.F 0 := by
  have m := quad_monic_degree (PadicInt.Coe.ringHom f.a) (PadicInt.Coe.ringHom f.b)
  refine ⟨m.1,le_of_eq m.2,?_,?_⟩
  · change (0:Q[X]).degree < (quad _ _).degree
    rw [m.2,degree_zero]; decide
  · refine ⟨-X*f.G,?_⟩
    unfold curve
    rw [←f.product]
    ring

#print axioms exact_factors
#print axioms Factors.weierstrass_divisor
end
end MagicSquareCenter.MixedDyadicDivisors
