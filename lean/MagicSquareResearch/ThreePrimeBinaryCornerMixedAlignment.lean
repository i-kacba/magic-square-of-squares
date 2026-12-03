import MagicSquareResearch.ThreePrimeBinaryQuotients

/-! Correlate the two physical triples in binary class 15. -/
namespace ThreePrimeResidual.Physical.Binary
namespace CornerMixed

private theorem as_sign {X z : G} (h : PM X z) : ∃ a : ℤ, (a=1 ∨ a= -1) ∧ X=(a:G)*z := by
  rcases h with H|H
  · exact ⟨1,Or.inl rfl,by simpa using H⟩
  · exact ⟨-1,Or.inr rfl,by simpa using H⟩

private theorem coincide {X Y z : G} (p : PM X z) (q : PM Y z) (nz : z.im≠0)
    (e : X.im=Y.im) : X=Y := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;>
    first | rfl | (exfalso; simp only [Zsqrtd.im_neg] at e; omega)

theorem alignment {A : Fin 3 → G} (B : Blocks A) {x y μ h : ℤ}
    (pq : IsQuotient 15 A x y false μ) (qh : IsQuotient 15 A x y true h)
    (nz : ∀ j, offset (namedWord 15 A j)≠0) :
    let P := (A 0)^4; let Q := (A 1)^4; let U := (A 2)^2; let V := star U
    ∃ a b c d : ℤ, (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧ (c=1 ∨ c= -1) ∧ (d=1 ∨ d= -1) ∧
      (a:G)*Q*V+(b:G)*star Q*U+(c:G)*Q*U=(μ:G)*V*star P ∧
      (2*a:G)*P*V+(c:G)*P*U+(d:G)*star P*U=(2*h:G)*V*star Q := by
  let W := namedWord 15 A
  let P := (A 0)^4
  let Q := (A 1)^4
  let U := (A 2)^2
  let V := star U
  obtain ⟨X,T,H⟩ := pq
  obtain ⟨Y,L,K⟩ := qh
  have E0 : PM (X 0) ((star (W 0))^2) := (T 0).1
  have E1 : PM (X 1) ((star (W 1))^2) := (T 1).1
  have E2 : PM (X 2) ((star (W 2))^2) := (T 2).1
  have E3 : PM (Y 2) ((W 3)^2) := (L 2).1
  have ni (j : Fin 4) : ((star (W j))^2).im≠0 := by
    rw [←star_pow,Zsqrtd.im_star]
    exact neg_ne_zero.mpr (nz j)
  have Y0 : Y 0=X 0 := coincide (L 0).1 E0 (ni 0) ((L 0).2.trans (T 0).2.symm)
  have Y1 : Y 1=X 2 := coincide (L 1).1 E2 (ni 2) ((L 1).2.trans (T 2).2.symm)
  obtain ⟨a,sa,va⟩ := as_sign E0
  obtain ⟨b,sb,vb⟩ := as_sign E1
  obtain ⟨c,sc,vc⟩ := as_sign E2
  obtain ⟨d,sd,vd⟩ := as_sign E3
  have digits : ∀ j i, namedDigit 15 j i=(![![0,0,1],![0,2,0],![0,0,0],![0,2,2]] : Matrix3) j i := by decide +kernel
  have nw : ∀ j, (star (W j))^2=(![P*Q*(U*V),P*star Q*U^2,P*Q*U^2,P*star Q*V^2] : Fin 4 → G) j := by
    intro j
    dsimp only [W,namedWord,value]
    simp only [digits]
    fin_cases j <;> simp [P,Q,U,V,part,star_mul,star_pow] <;> ring
  have w3 : (W 3)^2=star P*Q*U^2 := by
    have e := congrArg star (nw 3)
    simpa [V,star_pow,star_mul,mul_comm,mul_left_comm,mul_assoc] using e
  have norm (i : Fin 3) : (normZ (A i):G)^4=(A i)^4*star ((A i)^4) := by
    rw [normZ_eq,Zsqrtd.norm_eq_mul_conj,mul_pow,star_pow]
  have third : (normZ (A 2):G)^2=U*V := by
    simp [U,V,normZ_eq,Zsqrtd.norm_eq_mul_conj,mul_pow,star_pow]
  have non (i : Fin 3) : A i≠0 := EFEComposite.nonzero_of_norm_gt (B.big i)
  have F0 : (((normZ (A 0)^2*normZ (A 2))^2*μ:ℤ):G)=(μ:G)*(U*V)*(P*star P) := by
    push_cast; dsimp only [P]; rw [←norm,←third]; ring
  have F1 : ((2*(normZ (A 1)^2*normZ (A 2))^2*h:ℤ):G)=(2*h:G)*(U*V)*(Q*star Q) := by
    push_cast; dsimp only [Q]; rw [←norm,←third]; ring
  change X 0+X 1+X 2=((1*(normZ (A 0)^2*normZ (A 2))^2*μ:ℤ):G) at H
  change Y 0+Y 0+Y 1+Y 2=((2*(normZ (A 1)^2*normZ (A 2))^2*h:ℤ):G) at K
  rw [one_mul,va,vb,vc,nw,nw,nw,F0] at H
  rw [Y0,Y1,va,vc,vd,nw,nw,w3,F1] at K
  refine ⟨a,b,c,d,sa,sb,sc,sd,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 (non 0)) (pow_ne_zero 2 (non 2)) : P*U≠0)
    change (a:G)*(P*Q*(U*V))+(b:G)*(P*star Q*U^2)+(c:G)*(P*Q*U^2)=_ at H
    linear_combination H
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 (non 1)) (pow_ne_zero 2 (non 2)) : Q*U≠0)
    change (a:G)*(P*Q*(U*V))+(a:G)*(P*Q*(U*V))+(c:G)*(P*Q*U^2)+(d:G)*(star P*Q*U^2)=_ at K
    linear_combination K

#print axioms alignment
end CornerMixed
end ThreePrimeResidual.Physical.Binary
