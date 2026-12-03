import MagicSquareResearch.ThreePrimeBinaryQuotients
import MagicSquareResearch.ThreePrimeBinaryComparison

/-! Physical alignment of the two full rows in the 211/211 form. -/
namespace ThreePrimeResidual.Physical.Binary

private theorem as_sign {X z : G} (h : PM X z) : ∃ a : ℤ, (a=1 ∨ a= -1) ∧ X=(a:G)*z := by
  rcases h with H|H
  · exact ⟨1,Or.inl rfl,by simpa using H⟩
  · exact ⟨-1,Or.inr rfl,by simpa using H⟩

private theorem correlate {X Y w : G} (p : PM X ((star w)^2)) (q : PM Y (w^2)) (nz : offset w≠0) :
    (X.im=Y.im → Y= -star X) ∧ (X.im= -Y.im → Y=star X) := by
  rw [←star_pow] at p
  change (w^2).im≠0 at nz
  generalize eq : w^2=z at p q nz
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> constructor <;> intro H <;>
    simp only [star_neg,star_star,neg_neg,Zsqrtd.im_star,Zsqrtd.im_neg] at H ⊢ <;>
    first | rfl | (exfalso; omega)

/-- Cancel the full block from each signed Gaussian sum. The two retained
edges have the same and opposite target imaginary parts, respectively. -/
theorem edge_alignment {A : Fin 3 → G} (B : Blocks A) {x y μ h : ℤ}
    (pq : IsQuotient 16 A x y false μ) (qh : IsQuotient 16 A x y true h)
    (nz : ∀ j, offset (namedWord 16 A j)≠0) :
    let P := (A 0)^4; let Q := (A 1)^4; let R := (A 2)^4; let S := (normZ (A 2):G)^2
    ∃ a b c d : ℤ, (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧ (c=1 ∨ c= -1) ∧ (d=1 ∨ d= -1) ∧
      (2*a:G)*Q*R+(c:G)*star Q*S+(d:G)*star Q*R=(2*μ:G)*S*star P ∧
      (2*b:G)*P*star R+(-c:G)*star P*S+(d:G)*star P*star R=(2*h:G)*S*star Q := by
  let W := namedWord 16 A
  let P := (A 0)^4
  let Q := (A 1)^4
  let R := (A 2)^4
  let S := (normZ (A 2):G)^2
  obtain ⟨X,U,H⟩ := pq
  obtain ⟨Y,V,K⟩ := qh
  have E0 : PM (X 0) ((star (W 0))^2) := (U 0).1
  have E1 : PM (Y 0) ((star (W 1))^2) := (V 0).1
  have E2 : PM (X 1) ((star (W 2))^2) := (U 1).1
  have E3 : PM (X 2) ((star (W 3))^2) := (U 2).1
  have Y2 : Y 1= -star (X 1) := (correlate E2 (V 1).1 (nz 2)).1 ((U 1).2.trans (V 1).2.symm)
  have Y3 : Y 2=star (X 2) := (correlate E3 (V 2).1 (nz 3)).2 (by
    change (X 2).im= -(Y 2).im
    have X3 : (X 2).im= -(x-y) := (U 2).2
    have Y3 : (Y 2).im=x-y := (V 2).2
    rw [X3,Y3])
  obtain ⟨a,sa,va⟩ := as_sign E0
  obtain ⟨b,sb,vb⟩ := as_sign E1
  obtain ⟨c,sc,vc⟩ := as_sign E2
  obtain ⟨d,sd,vd⟩ := as_sign E3
  have digits : ∀ j i, namedDigit 16 j i=(![![0,0,0],![0,0,2],![0,2,1],![0,2,0]] : Matrix3) j i := by decide +kernel
  have nw : ∀ j, (star (W j))^2=(![P*Q*R,P*Q*star R,P*star Q*S,P*star Q*R] : Fin 4 → G) j := by
    intro j
    dsimp only [W,namedWord,value]
    simp only [digits]
    fin_cases j <;> simp [P,Q,R,S,part,star_mul,star_pow,normZ_eq,Zsqrtd.norm_eq_mul_conj] <;> ring
  have non (i : Fin 3) : (A i)^4≠0 := by
    apply pow_ne_zero
    intro e
    have l := B.big i
    rw [e] at l
    norm_num [normZ] at l
  have norm (i : Fin 3) : (normZ (A i):G)^4=(A i)^4*star ((A i)^4) := by
    rw [normZ_eq,Zsqrtd.norm_eq_mul_conj,mul_pow,star_pow]
  have F0 : (2*(normZ (A 0)^2*normZ (A 2))^2*μ:G)=(2*μ:G)*S*(P*star P) := by
    dsimp only [S,P]; rw [←norm]; push_cast; ring
  have F1 : (2*(normZ (A 1)^2*normZ (A 2))^2*h:G)=(2*h:G)*S*(Q*star Q) := by
    dsimp only [S,Q]; rw [←norm]; push_cast; ring
  change X 0+X 0+X 1+X 2=(((2*(normZ (A 0)^2*normZ (A 2))^2*μ:ℤ)):G) at H
  change Y 0+Y 0+Y 1+Y 2=(((2*(normZ (A 1)^2*normZ (A 2))^2*h:ℤ)):G) at K
  push_cast at H K
  push_cast at F0 F1
  rw [va,vc,vd,nw,nw,nw,F0] at H
  rw [vb,Y2,Y3,vc,vd,nw,nw,nw,F1] at K
  change (a:G)*(P*Q*R)+(a:G)*(P*Q*R)+(c:G)*(P*star Q*S)+(d:G)*(P*star Q*R)=(2*μ:G)*S*(P*star P) at H
  change (b:G)*(P*Q*star R)+(b:G)*(P*Q*star R)-star ((c:G)*(P*star Q*S))+star ((d:G)*(P*star Q*R))=(2*h:G)*S*(Q*star Q) at K
  have cs : star S=S := by simp [S,star_pow]
  simp only [star_mul,star_intCast,star_star,cs] at K
  refine ⟨a,b,c,d,sa,sb,sc,sd,?_,?_⟩
  · apply mul_left_cancel₀ (non 0); linear_combination H
  · apply mul_left_cancel₀ (non 1); linear_combination K

#print axioms edge_alignment
end ThreePrimeResidual.Physical.Binary
