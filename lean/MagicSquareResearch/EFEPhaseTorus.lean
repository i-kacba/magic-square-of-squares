import MagicSquareResearch.EFEPhaseFibers
import MagicSquareResearch.EFECoordinate

/-! Common-denominator models of all four EFE determinant curves on the phase torus. -/
namespace ThreePrimeResidual.EFEPhaseTorus
open FullPrime EFEFullPrime EFEPhaseFibers

def powers : Pattern → Fin 4 → ℕ × ℕ
  | .A => ![(0,0),(0,2),(3,1),(4,2)]
  | .B => ![(0,0),(0,2),(3,2),(4,1)]
  | .C => ![(0,0),(4,2),(1,1),(4,0)]
  | .D => ![(0,0),(4,0),(1,1),(4,2)]

def words {R : Type*} [CommRing R] (P : Pattern) (rev : Bool) (x y : R) (j : Fin 4) :=
  let ij := powers P j
  if rev then x^(4-ij.1)*y^(2-ij.2) else x^ij.1*y^ij.2

private def plus {R : Type*} [CommRing R] (z : Fin 4 → R) (s t : Bool) :=
  z 0 + signed s (z 1) - signed t (z 2)
private def minus {R : Type*} [CommRing R] (z : Fin 4 → R) (s v : Bool) :=
  z 0 - signed s (z 1) - signed v (z 3)

def equation {R : Type*} [CommRing R] (P : Pattern) (x y : R) (s t v : Bool) :=
  plus (words P true x y) s t * minus (words P false x y) s v -
  plus (words P false x y) s t * minus (words P true x y) s v

private def scale (a c : G) := (star a)^8 * (star c)^4

private theorem column_words (P : Pattern) {a c : G} (ha : a≠0) (hc : c≠0) (rev : Bool) (j : Fin 4) :
    emb (if rev then star (strippedColumn P a c j) else strippedColumn P a c j) =
    emb (scale a c) * words P rev (phase a) (phase c) j := by
  have ua : emb (star a)≠0 := emb_ne (by simpa using ha)
  have uc : emb (star c)≠0 := emb_ne (by simpa using hc)
  rw [EFECoordinate.columns_model]
  cases rev <;> cases P <;> fin_cases j <;>
    norm_num [words,powers,scale,EFECoordinate.model,phase,star_mul,star_pow,map_pow,map_mul,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> field_simp <;> exact Or.inl True.intro

private theorem zero_cross {S T : G} (h : proj S T=0) :
    star S*T-S*star T=0 := by
  have self (w : G) (hw : w.im=0) : w=star w := by ext <;> simp [hw]
  have k := self _ h
  rw [star_mul,star_star,mul_comm (star T)] at k
  exact sub_eq_zero.mpr k

private theorem linear_parts (P : Pattern) {a c : G} (ha : a≠0) (hc : c≠0) (rev s t v : Bool) :
    let z := strippedColumn P a c
    let W := words P rev (phase a) (phase c)
    emb (if rev then star (errorPlus z s t) else errorPlus z s t) = emb (scale a c)*plus W s t ∧
    emb (if rev then star (errorMinus z s v) else errorMinus z s v) = emb (scale a c)*minus W s v := by
  have h := column_words P ha hc rev
  cases rev <;> cases s <;> cases t <;> cases v <;>
    dsimp only at * <;>
    simp only [Bool.false_eq_true,if_false,if_true] at h <;>
    simp only [errorPlus,errorMinus,plus,minus,signed,ite_false,ite_true,Bool.false_eq_true,
      star_add,star_sub,star_neg,map_add,map_sub,map_neg,h,mul_add,mul_sub,mul_neg,true_and]

theorem equation_of_det (P : Pattern) {a c : G} (ha : a≠0) (hc : c≠0) (s t v : Bool)
    (det : EFECoordinate.determinant P a c s t v=0) : equation P (phase a) (phase c) s t v=0 := by
  have hz := congrArg emb (zero_cross det)
  simp only [map_sub,map_mul,map_zero] at hz
  have := linear_parts P ha hc true s t v
  have h := linear_parts P ha hc false s t v
  dsimp only at this h
  simp only [Bool.false_eq_true,if_false,if_true] at this h
  rw [this.1,h.2,h.1,this.2] at hz
  have scale_ne : emb (scale a c) ≠ 0 :=
    emb_ne (mul_ne_zero (pow_ne_zero _ (by simpa using ha)) (pow_ne_zero _ (by simpa using hc)))
  have product : emb (scale a c)^2 * equation P (phase a) (phase c) s t v=0 := by
    unfold equation
    linear_combination hz
  exact (mul_eq_zero.mp product).resolve_left (pow_ne_zero _ scale_ne)

theorem off_axes {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r) :
    phase a * phase c ≠ 1 ∧ phase a * phase c ≠ -1 := by
  have H := EFESaturatedAxes.no_conjugate_alignment hp hr pr po na nc
  have rel : phase a * phase c = emb ((a*c)^2) / emb (star ((a*c)^2)) := by
    simp [phase,star_pow,star_mul,map_pow,map_mul,div_mul_div_comm,mul_pow,mul_comm]
  have den : emb (star ((a*c)^2)) ≠ 0 := emb_ne (by
    simp [generator_ne hp na,generator_ne hr nc])
  rw [rel]
  constructor
  · intro h
    apply H
    exact Or.inl ((IsFractionRing.injective G K) (by simpa using (div_eq_iff den).mp h))
  · intro h
    apply H
    exact Or.inr ((IsFractionRing.injective G K) (by simpa using (div_eq_iff den).mp h))

def points (P : Pattern) (s t v : Bool) := {z : K × K |
  z.1≠0 ∧ z.2≠0 ∧ z.1*z.2≠1 ∧ z.1*z.2≠ -1 ∧ equation P z.1 z.2 s t v=0}

def rootSet (P : Pattern) := {e : ℕ | ∃ (p q r : ℕ) (a b c : G),
  p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠r ∧ p%2=1 ∧ q%2=1 ∧ r%2=1 ∧
  normZ a=p ∧ normZ b=q ∧ normZ c=r ∧ e=p^2*q*r ∧
  (let d := fun j => offset (EFEFullPrime.column P a b c j)
   Layout (d 0) (d 1) (d 2) (d 3))}

/-- Arithmetic half of the finiteness argument, for the exact four matrices. -/
theorem finite_roots_of_finite_points (P : Pattern)
    (fin : ∀ s t v, (points P s t v).Finite) : (rootSet P).Finite := by
  let T := ⋃ (s : Bool), ⋃ (t : Bool), ⋃ (v : Bool), points P s t v
  have finiteT : T.Finite := Set.finite_iUnion (fun s => Set.finite_iUnion (fun t =>
    Set.finite_iUnion (fin s t)))
  apply (finite_centers P finiteT).subset
  rintro e ⟨p,q,r,a,b,c,hp,hq,hr,pr,po,qo,ro,na,nb,nc,he,hL⟩
  have ao : Odd (normZ a) := by rw [na,Int.odd_iff]; exact_mod_cast po
  have co : Odd (normZ c) := by rw [nc,Int.odd_iff]; exact_mod_cast ro
  obtain ⟨s,t,v,hdet,_,_,_⟩ := (exact_frame hq qo P nb ao co).mp hL
  have axis := off_axes hp hr pr po na nc
  have pn {p : ℕ} {a : G} (hp : p.Prime) (na : normZ a=p) : phase a≠0 := by
    have nz := generator_ne hp na
    exact div_ne_zero (emb_ne (pow_ne_zero _ nz)) (emb_ne (pow_ne_zero _ (by simpa using nz)))
  refine ⟨p,q,r,a,b,c,hp,hq,hr,po,qo,ro,na,nb,nc,?_,he,hL⟩
  exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨v,
    pn hp na,pn hr nc,axis.1,axis.2,equation_of_det P (generator_ne hp na) (generator_ne hr nc) s t v hdet⟩⟩⟩

#print axioms equation_of_det
#print axioms off_axes
#print axioms finite_roots_of_finite_points
end ThreePrimeResidual.EFEPhaseTorus
