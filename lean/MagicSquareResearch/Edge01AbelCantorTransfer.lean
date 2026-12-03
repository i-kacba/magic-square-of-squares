import MagicSquareResearch.Edge01AbelCantorSteps

/-! Each finite certificate lifts to a Cantor addition in the rational affine class group. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

open Polynomial Edge01SquareDisk
noncomputable section

local instance : Nontrivial M := ⟨⟨0,1,by decide +kernel⟩⟩

abbrev modelM : M[X] := curvePolynomial M

theorem quadratic_degree {S : Type*} [Ring S] [Nontrivial S] (a b : S) :
    (quadratic a b).natDegree=2 := (isMonicOfDegree_add_add_two b a).natDegree_eq

theorem chart_quadratic (A : IntegralChart) (h : A.u.natDegree=2) :
    A.u=quadratic (A.u.coeff 0) (A.u.coeff 1) := by
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ 2
  · interval_cases n
    · simp [quadratic,coeff_X_pow,coeff_C_mul]
    · simp [quadratic,coeff_X_pow,coeff_C_mul,coeff_X]
    · rw [←h,A.monic.coeff_natDegree]
      rw [h]
      simp [quadratic,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
  · have E := coeff_eq_zero_of_natDegree_lt (p:=A.u) (show A.u.natDegree<n by omega)
    simp [E,quadratic,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,
      show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,
      show 2≠n by omega,show 1≠n by omega,show 0≠n by omega]

theorem lift_quad_inverse {g : R[X]} (A : IntegralChart) (deg : A.u.natDegree=2)
    {a b r₀ r₁ k : M} {q : M[X]}
    (u : A.u.map reduction=quadratic a b)
    (div : linear r₀ r₁+quadratic a b*q=g.map reduction)
    (rem : (linear r₀ r₁).degree<(quadratic a b).degree)
    (inv : (r₀^2-r₀*r₁*b+r₁^2*a)*k=1) :
    ∃ i : R[X], A.u∣g*i-1 ∧
      i.map reduction=linear ((r₀-r₁*b)*k) (-r₁*k) := by
  have quotient := (lift_division (g:=g) A.monic q (linear r₀ r₁) (by rwa [u]) (by rwa [u])).2
  have Am := chart_quadratic A deg
  have H := congrArg (Polynomial.map reduction) Am
  rw [u,map_quadratic] at H
  have H0 : reduction (A.u.coeff 0)=a := by
    have e := congrArg (fun p : M[X] => p.coeff 0) H.symm
    simpa [quadratic,coeff_X_pow] using e
  have H1 : reduction (A.u.coeff 1)=b := by
    have e := congrArg (fun p : M[X] => p.coeff 1) H.symm
    simpa [quadratic,coeff_X_pow,coeff_C_mul,coeff_X] using e
  rw [Am] at quotient ⊢
  obtain ⟨i,hi,ri⟩ := invert_quadratic (g:=g) quotient (by rwa [H0,H1])
  exact ⟨i,hi,by rwa [H1] at ri⟩

theorem certified_reduction (A B : IntegralChart) {w : R[X]}
    (d₀ : 3≤A.u.natDegree+B.u.natDegree) (d₁ : A.u.natDegree+B.u.natDegree≤4)
    (wsmall : w.natDegree < A.u.natDegree+B.u.natDegree)
    (div : A.u*B.u∣model-w^2) (ha : A.u∣w-A.v) (hb : B.u∣w-B.v)
    {U₁ U₂ W V t : M[X]} {a b c k : M}
    (m₁ : A.u.map reduction=U₁) (m₂ : B.u.map reduction=U₂)
    (mw : w.map reduction=W)
    (hQ : U₁*U₂*(Polynomial.C c*quadratic a b)=modelM-W^2)
    (hV : V+quadratic a b*t= -W)
    (dV : V.degree<(quadratic a b).degree) (hck : c*k=1) :
    ∃ C : IntegralChart, C.u.natDegree=2 ∧ C.u.map reduction=quadratic a b ∧
      C.v.map reduction=V ∧ chartClass C.exact=chartClass A.exact+chartClass B.exact := by
  let Q := Polynomial.C c*quadratic a b
  have q : (reducedQuotient A B w).map reduction=Q := by
    apply (lift_division (g:=model-w^2) (A.monic.mul B.monic) Q 0 ?_ ?_).1
    · simpa only [zero_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
        m₁,m₂,mw,map_curve,Q] using hQ
    · rw [degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr
        ((A.monic.mul B.monic).map reduction).ne_zero)
  have qc : reduction ((reducedQuotient A B w).coeff 2)=c := by
    rw [←coeff_map,q]
    change (Polynomial.C c*quadratic a b).coeff 2=c
    simp [quadratic,coeff_X_pow,coeff_C_mul]
  obtain ⟨C,dC,mC,mv,cl⟩ := finish_reduction A B d₀ d₁ wsmall div ha hb
    (k:=k) (by rwa [qc])
  have U : C.u.map reduction=quadratic a b := by
    rw [mC,q]
    change Polynomial.C k*(Polynomial.C c*quadratic a b)=quadratic a b
    rw [←mul_assoc,←map_mul,mul_comm k,hck,map_one,one_mul]
  have V' : C.v.map reduction=V := by
    rw [mv,mw,U]
    exact (div_modByMonic_unique t V (quadratic_monic a b) ⟨hV,dV⟩).2
  exact ⟨C,dC,U,V',cl⟩

#print axioms lift_quad_inverse
#print axioms certified_reduction

theorem linear_degree_lt (a b c d : M) : (linear a b).degree<(quadratic c d).degree := by
  have K : (linear a b).natDegree≤1 := by
    unfold linear
    have H := natDegree_add_le (Polynomial.C a) (Polynomial.C b*X)
    have E := natDegree_mul_le (p:=Polynomial.C b) (q:=(X:M[X]))
    rw [natDegree_C,natDegree_X] at E
    rw [natDegree_C] at H
    omega
  rw [degree_eq_natDegree (quadratic_monic c d).ne_zero,quadratic_degree]
  exact (degree_le_natDegree (p:=linear a b)).trans_lt (by exact_mod_cast (show (linear a b).natDegree<2 by omega))

theorem certified_secant (A B : IntegralChart) (degA : A.u.natDegree=1 ∨ A.u.natDegree=2)
    (degB : B.u.natDegree=2)
    {U₁ V₁ V₂ q₀ q₁ W t : M[X]} {a b r₀ r₁ i s₀ s₁ α β γ δ c k : M}
    (mA : A.u.map reduction=U₁) (vA : A.v.map reduction=V₁)
    (mB : B.u.map reduction=quadratic a b) (vB : B.v.map reduction=V₂)
    (iDiv : linear r₀ r₁+quadratic a b*q₀=U₁)
    (inv : (r₀^2-r₀*r₁*b+r₁^2*a)*i=1)
    (wDiv : linear s₀ s₁+quadratic a b*q₁=(V₂-V₁)*linear ((r₀-r₁*b)*i) (-r₁*i))
    (wEq : V₁+U₁*linear s₀ s₁=W)
    (hQ : U₁*quadratic a b*(Polynomial.C c*quadratic α β)=modelM-W^2)
    (hV : linear γ δ+quadratic α β*t= -W)
    (hck : c*k=1) :
    ∃ C : IntegralChart, C.u.natDegree=2 ∧ C.u.map reduction=quadratic α β ∧
      C.v.map reduction=linear γ δ ∧ chartClass C.exact=chartClass A.exact+chartClass B.exact := by
  obtain ⟨j,hj,mj⟩ := lift_quad_inverse (g:=A.u) B degB mB (iDiv.trans mA.symm)
    (linear_degree_lt ..) inv
  have E := (lift_division (g:=(B.v-A.v)*j) B.monic q₁ (linear s₀ s₁)
    (by simpa only [mB,Polynomial.map_mul,Polynomial.map_sub,vA,vB,mj] using wDiv)
    (by rw [mB]; exact linear_degree_lt ..)).2
  have eq : (secantOrd A B j).map reduction=W := by
    simpa only [secantOrd,Polynomial.map_add,Polynomial.map_mul,vA,mA,E] using wEq
  obtain ⟨ha,hb,hd⟩ := secant_congruences A B hj
  exact certified_reduction A B (by omega) (by omega) (secant_bound A B j) hd ha hb
    mA mB eq hQ hV (linear_degree_lt ..) hck

theorem certified_tangent (A : IntegralChart) (deg : A.u.natDegree=2)
    {Q q₀ q₁ W t : M[X]} {a b v₀ v₁ r₀ r₁ i s₀ s₁ α β γ δ c k : M}
    (mA : A.u.map reduction=quadratic a b) (vA : A.v.map reduction=linear v₀ v₁)
    (aDiv : quadratic a b*Q=modelM-(linear v₀ v₁)^2)
    (iDiv : linear r₀ r₁+quadratic a b*q₀=2*linear v₀ v₁)
    (inv : (r₀^2-r₀*r₁*b+r₁^2*a)*i=1)
    (wDiv : linear s₀ s₁+quadratic a b*q₁=Q*linear ((r₀-r₁*b)*i) (-r₁*i))
    (wEq : linear v₀ v₁+quadratic a b*linear s₀ s₁=W)
    (hQ : quadratic a b*quadratic a b*(Polynomial.C c*quadratic α β)=modelM-W^2)
    (hV : linear γ δ+quadratic α β*t= -W)
    (hck : c*k=1) :
    ∃ C : IntegralChart, C.u.natDegree=2 ∧ C.u.map reduction=quadratic α β ∧
      C.v.map reduction=linear γ δ ∧ chartClass C.exact=chartClass A.exact+chartClass A.exact := by
  have qEq := (lift_division (g:=model-A.v^2) A.monic Q 0
    (by simpa only [zero_add,mA,vA,Polynomial.map_sub,Polynomial.map_pow,map_curve] using aDiv)
    (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (A.monic.map _).ne_zero))).1
  obtain ⟨j,hj,mj⟩ := lift_quad_inverse (g:=2*A.v) A deg mA
    (by simpa only [Polynomial.map_mul,Polynomial.map_ofNat,vA] using iDiv)
    (linear_degree_lt ..) inv
  have E := (lift_division (g:=((model-A.v^2)/ₘ A.u)*j) A.monic q₁ (linear s₀ s₁)
    (by simpa only [mA,Polynomial.map_mul,qEq,mj] using wDiv)
    (by rw [mA]; exact linear_degree_lt ..)).2
  have eq : (tangentOrd A j).map reduction=W := by
    simpa only [tangentOrd,Polynomial.map_add,Polynomial.map_mul,vA,mA,E] using wEq
  obtain ⟨ha,hd⟩ := tangent_congruences A hj
  exact certified_reduction A A (by omega) (by omega) (tangent_bound A j) hd ha ha
    mA mA eq hQ hV (linear_degree_lt ..) hck

#print axioms certified_secant
#print axioms certified_tangent

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor
