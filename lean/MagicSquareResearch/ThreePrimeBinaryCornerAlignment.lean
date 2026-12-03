import MagicSquareResearch.ThreePrimeBinaryQuotients
import MagicSquareResearch.ThreePrimeBinaryComparison

/-! Physical alignment of the two full rows in the 111/111 form. -/
namespace ThreePrimeResidual.Physical.Binary

private theorem as_sign {X z : G} (h : PM X z) : ∃ a : ℤ, (a=1 ∨ a= -1) ∧ X=(a:G)*z := by
  rcases h with H|H
  · exact ⟨1,Or.inl rfl,by simpa using H⟩
  · exact ⟨-1,Or.inr rfl,by simpa using H⟩

private theorem same_sign {X Y z : G} (p : PM X z) (q : PM Y z) (non : z.im≠0) :
    (X.im=Y.im → Y=X) ∧ (X.im= -Y.im → Y= -X) := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> constructor <;> intro H <;>
    (try simp only [neg_neg,Zsqrtd.im_neg] at H ⊢) <;> first | rfl | (exfalso; omega)

/-- The first Gaussian sum is negated to use the signs of Schwarz (92). -/
theorem corner_alignment {A : Fin 3 → G} {x y μ h : ℤ}
    (pq : IsQuotient 14 A x y false μ) (qh : IsQuotient 14 A x y true h)
    (B : Blocks A) (nz : ∀ j, offset (namedWord 14 A j)≠0) :
    let P := (A 0)^4; let Q := (A 1)^4; let R := (A 2)^4; let S := (normZ (A 2):G)^2
    ∃ a b c d : ℤ, (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧ (c=1 ∨ c= -1) ∧ (d=1 ∨ d= -1) ∧
      (c:G)*star Q*R-(a:G)*Q*S-(b:G)*Q*R=(-μ:G)*S*star P ∧
      (d:G)*star P*R+(a:G)*P*S-(b:G)*P*R=(h:G)*S*star Q := by
  let W := namedWord 14 A
  let P := (A 0)^4
  let Q := (A 1)^4
  let R := (A 2)^4
  let S := (normZ (A 2):G)^2
  obtain ⟨X,U,H⟩ := pq
  obtain ⟨Y,V,K⟩ := qh
  have E0 : PM (X 0) ((star (W 0))^2) := (U 0).1
  have E1 : PM (X 1) ((star (W 1))^2) := (U 1).1
  have E2 : PM (X 2) ((star (W 2))^2) := (U 2).1
  have E3 : PM (Y 2) ((W 3)^2) := (V 2).1
  have nonim (i : Fin 4) : ((star (W i))^2).im≠0 := by
    rw [←star_pow,Zsqrtd.im_star]; exact neg_ne_zero.mpr (nz i)
  have Y0 : Y 0=X 0 := (same_sign E0 (V 0).1 (nonim 0)).1 ((U 0).2.trans (V 0).2.symm)
  have Y1 : Y 1= -(X 1) := (same_sign E1 (V 1).1 (nonim 1)).2 (by
    have X1 : (X 1).im=y := (U 1).2
    have Y1 : (Y 1).im= -y := (V 1).2
    rw [X1,Y1,neg_neg])
  obtain ⟨a,sa,va⟩ := as_sign E0
  obtain ⟨b,sb,vb⟩ := as_sign E1
  obtain ⟨c,sc,vc⟩ := as_sign E2
  obtain ⟨d,sd,vd⟩ := as_sign E3
  have digits : ∀ j i, namedDigit 14 j i=(![![0,0,1],![0,0,0],![0,2,0],![0,2,2]] : Matrix3) j i := by decide +kernel
  have nw : ∀ j, (star (W j))^2=(![P*Q*S,P*Q*R,P*star Q*R,P*star Q*star R] : Fin 4 → G) j := by
    intro j
    dsimp only [W,namedWord,value]
    simp only [digits]
    fin_cases j <;> simp [P,Q,R,S,part,star_mul,star_pow,normZ_eq,Zsqrtd.norm_eq_mul_conj] <;> ring
  have n3 : (W 3)^2=star P*Q*R := by
    have eq := congrArg star (nw 3)
    change star ((star (W 3))^2)=star (P*star Q*star R) at eq
    simpa only [star_pow,star_star,star_mul,mul_comm,mul_left_comm,mul_assoc] using eq
  have non (i : Fin 3) : (A i)^4≠0 := by
    apply pow_ne_zero
    intro e
    have l := B.big i
    rw [e] at l
    norm_num [normZ] at l
  have norm (i : Fin 3) : (normZ (A i):G)^4=(A i)^4*star ((A i)^4) := by
    rw [normZ_eq,Zsqrtd.norm_eq_mul_conj,mul_pow,star_pow]
  have F0 : ((normZ (A 0)^2*normZ (A 2))^2*μ:G)=(μ:G)*S*(P*star P) := by
    dsimp only [S,P]; rw [←norm]; ring
  have F1 : ((normZ (A 1)^2*normZ (A 2))^2*h:G)=(h:G)*S*(Q*star Q) := by
    dsimp only [S,Q]; rw [←norm]; ring
  change X 0+X 1+X 2=(((1*(normZ (A 0)^2*normZ (A 2))^2*μ:ℤ)):G) at H
  change Y 0+Y 1+Y 2=(((1*(normZ (A 1)^2*normZ (A 2))^2*h:ℤ)):G) at K
  simp only [one_mul,Int.cast_mul,Int.cast_pow] at H K
  rw [va,vb,vc,nw,nw,nw,F0] at H
  rw [Y0,Y1,vd,va,vb,nw,nw,n3,F1] at K
  change (a:G)*(P*Q*S)+(b:G)*(P*Q*R)+(c:G)*(P*star Q*R)=(μ:G)*S*(P*star P) at H
  change (a:G)*(P*Q*S)-((b:G)*(P*Q*R))+(d:G)*(star P*Q*R)=(h:G)*S*(Q*star Q) at K
  refine ⟨a,b,-c,d,sa,sb,by omega,sd,?_,?_⟩
  · apply mul_left_cancel₀ (non 0); push_cast; linear_combination -H
  · apply mul_left_cancel₀ (non 1); linear_combination K

#print axioms corner_alignment
end ThreePrimeResidual.Physical.Binary
