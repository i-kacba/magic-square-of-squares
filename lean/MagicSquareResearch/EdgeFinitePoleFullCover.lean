import MagicSquareResearch.EdgeFinitePoleFullCriterion

/-! Reconstruction of the algebraic upper-cover ordinates from the local criterion. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

private theorem map_finite_left {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (j : Fin 3) (x : K) :
    f (finitePoleLeftValue j x)=finitePoleLeftValue j (f x) := by
  fin_cases j <;> simp [finitePoleLeftValue,map_ofNat]

private theorem map_finite_right {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (j : Fin 3) (x : K) :
    f (finitePoleRightValue j x)=finitePoleRightValue j (f x) := by
  fin_cases j <;> simp [finitePoleRightValue,map_ofNat]

private theorem map_finite_factors {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (t : K) (i : Fin 4) :
    f (factors t 1 i)=factors (f t) 1 i := by
  fin_cases i <;> simp [factors,map_ofNat]

private theorem map_finite_t {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (j : Fin 3) (x : K) :
    f (finitePoleAbscissa j x)=finitePoleAbscissa j (f x) := by
  fin_cases j <;> simp [finitePoleAbscissa,map_ofNat]

/-- On each nonzero parameter the local criterion recovers both algebraic
ordinates, the two diagonal quartics, and the six signed square tests. -/
theorem finite_pole_reconstruct_cover {p : ℕ} [Fact p.Prime] (j : Fin 3) {x : ℤ_[p]}
    (hx : x ≠ 0) (H : FinitePoleLocal j x) :
    let t := finitePoleAbscissa j (x:ℚ_[p])
    ∃ B C y v : ℚ_[p],
      y=(x:ℚ_[p])^2*(6545*(B*C)^2) ∧ y≠0 ∧
      77*(finitePoleR j (x:ℚ_[p]) B C)^4+3=5*(finitePoleS j (x:ℚ_[p]) B C)^4 ∧
      17*(finitePoleR j (x:ℚ_[p]) B C)^4+63=5*(finitePoleU j (x:ℚ_[p]) B C)^4 ∧
      y^2=t*(t+51)*(t+4851) ∧
      factors t 1 0 * factors t 1 1 * factors t 1 2 * factors t 1 3=(2*y*v)^2 ∧
      (∀ i : Fin 4, ∃ u : ℚ_[p], factors t 1 i=(upperCover i:ℚ_[p])*u^2) ∧
      ∀ (i : Fin 3) (s : ℤ_[p]), (s=1 ∨ s= -1) →
        IsSquare (signedEdgeTest t y (s:ℚ_[p]) i) := by
  obtain ⟨b,c,hb,hc,eB,eC,F,S⟩ := H
  let f := PadicInt.Coe.ringHom (p := p)
  let t := finitePoleAbscissa j (x:ℚ_[p])
  let y : ℚ_[p] := (x:ℚ_[p])^2*(6545*((b:ℚ_[p])*(c:ℚ_[p]))^2)
  have hy : y≠0 := mul_ne_zero (pow_ne_zero _ (PadicInt.coe_ne_zero.mpr hx))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero
      (PadicInt.coe_ne_zero.mpr (fun z => hb (by simp [z])))
      (PadicInt.coe_ne_zero.mpr (fun z => hc (by simp [z]))))))
  have E₁ : (finitePoleQuarticCoeff j:ℚ_[p])*(b:ℚ_[p])^4=finitePoleLeftValue j (x:ℚ_[p]) := by
    change (finitePoleQuarticCoeff j:ℚ_[p])*(f b)^4=finitePoleLeftValue j (f x)
    simpa only [map_mul,map_natCast,map_pow,map_finite_left] using congrArg f eB
  have E₂ : (finitePoleQuarticCoeff j:ℚ_[p])*(c:ℚ_[p])^4=finitePoleRightValue j (x:ℚ_[p]) := by
    change (finitePoleQuarticCoeff j:ℚ_[p])*(f c)^4=finitePoleRightValue j (f x)
    simpa only [map_mul,map_natCast,map_pow,map_finite_right] using congrArg f eC
  obtain ⟨e0,e1,e2⟩ := finite_pole_quartic_identity j E₁ E₂
  change t=1309*(finitePoleR j (x:ℚ_[p]) (b:ℚ_[p]) (c:ℚ_[p]))^4 at e0
  change t+51=85*(finitePoleS j (x:ℚ_[p]) (b:ℚ_[p]) (c:ℚ_[p]))^4 at e1
  change t+4851=385*(finitePoleU j (x:ℚ_[p]) (b:ℚ_[p]) (c:ℚ_[p]))^4 at e2
  have ey : y^2=t*(t+51)*(t+4851) := by
    rw [e2,e1,e0]
    fin_cases j <;> simp [y,finitePoleR,finitePoleS,finitePoleU] <;> ring
  have fr (i : Fin 4) : ∃ u : ℚ_[p], factors t 1 i=(upperCover i:ℚ_[p])*u^2 := by
    obtain ⟨u,e⟩ := F i
    refine ⟨u,?_⟩
    change factors (finitePoleAbscissa j (f x)) 1 i=(upperCover i:ℚ_[p])*(f u)^2
    simpa only [map_finite_factors,map_finite_t,map_mul,map_natCast,map_pow] using congrArg f e
  obtain ⟨r0,hr0⟩ := fr 0
  obtain ⟨r1,hr1⟩ := fr 1
  obtain ⟨r2,hr2⟩ := fr 2
  obtain ⟨r3,hr3⟩ := fr 3
  let v : ℚ_[p] := 6545*(r0*r1*r2*r3)/y
  refine ⟨b,c,y,v,rfl,hy,?_,?_,ey,?_,fr,S⟩
  · linear_combination (e1-e0)/17
  · linear_combination (e2-e0)/77
  · rw [hr0,hr1,hr2,hr3]
    dsimp [v]
    field_simp [hy]
    norm_num [upperCover]
    ring

#print axioms finite_pole_reconstruct_cover
end MagicSquares.Witness.EdgeSieve
