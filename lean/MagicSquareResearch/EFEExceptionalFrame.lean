import MagicSquareResearch.EFEExceptionalJoint
import MagicSquareResearch.EFEExceptionalWeights
import MagicSquareResearch.EFEDyadicFactor

/-! Exact transport of one exceptional orientation to the full-prime frame. -/
namespace ThreePrimeResidual.EFEExceptional
open FullPrime

def fullPattern : Matrix → EFEFullPrime.Pattern
  | .first => .A
  | .second => .B
  | .third => .C
  | .fourth => .D

theorem full_columns_eq (m : Matrix) (a b c : G) :
    column m a b c = EFEFullPrime.column (fullPattern m) a b c := by
  funext j
  cases m <;> fin_cases j <;> rfl

def stripSign (m : Matrix) (j : Fin 4) : ℤ :=
  signed (EFEFullPrime.qPositive (fullPattern m) j) 1

/-- Convert the integer sign at column j after applying the sign from strip. -/
def frameSign (m : Matrix) (j : Fin 4) (sign : ℤ) : Bool :=
  decide (stripSign m j * sign = -1)

private theorem stripSign_sq (m : Matrix) (j : Fin 4) : (stripSign m j)^2=1 := by
  unfold stripSign
  cases EFEFullPrime.qPositive (fullPattern m) j <;> norm_num [signed]

theorem frameSign_value (m : Matrix) (j : Fin 4) (sign x : ℤ) (hs : sign^2=1) :
    signed (frameSign m j sign) x = stripSign m j * sign * x := by
  let s := stripSign m j * sign
  have E : s^2=1 := by rw [show s=stripSign m j * sign from rfl,mul_pow,stripSign_sq,hs,one_mul]
  have F : (s-1)*(s+1)=0 := by linear_combination E
  have H : s=1 ∨ s= -1 := by rcases mul_eq_zero.mp F with H|H <;> omega
  change signed (decide (s= -1)) x = s*x
  rcases H with H|H <;> simp [H,signed]

private theorem attached_offset (b F : G) (pos : Bool) :
    offset (attach b pos F) = signed pos (proj (b^4) (strip pos F)) := by
  cases pos
  · simp [offset,attach,strip,proj,signed,star_pow,mul_pow,←pow_mul,mul_comm]
  · have H (w : G) : w.im = -(star w).im := by simp
    rw [offset,H]
    simp [attach,strip,proj,signed,star_pow,star_mul,mul_pow,←pow_mul]

private theorem weighted_offset (m : Matrix) (a b c : G) (j : Fin 4) :
    offset (column m a b c j) = stripSign m j *
      proj (b^4) (EFEFullPrime.strippedColumn (fullPattern m) a c j) := by
  rw [full_columns_eq]
  let P := fullPattern m
  have eq : EFEFullPrime.column P a b c j =
     attach b (EFEFullPrime.qPositive P j) (EFEFullPrime.baseColumn P a c j) := by
    cases h : EFEFullPrime.qPositive P j <;>
      simp [EFEFullPrime.column,EFEFullPrime.baseColumn,attach,h,factor] <;> ring
  change offset (EFEFullPrime.column P a b c j) = _
  rw [eq,attached_offset]
  unfold stripSign EFEFullPrime.strippedColumn
  cases EFEFullPrime.qPositive (fullPattern m) j <;> simp [P,signed]

private theorem projection_plus (b : G) (z : Fin 4 → G) (s t : Bool) :
    proj b (errorPlus z s t)=proj b (z 0)+signed s (proj b (z 1))-signed t (proj b (z 2)) := by
  cases s <;> cases t <;> simp [proj,errorPlus,signed,mul_add,mul_sub] <;> ring

private theorem projection_minus (b : G) (z : Fin 4 → G) (s v : Bool) :
    proj b (errorMinus z s v)=proj b (z 0)-signed s (proj b (z 1))-signed v (proj b (z 3)) := by
  cases s <;> cases v <;> simp [proj,errorMinus,signed,mul_sub] <;> ring

theorem signed_to_projections (m : Matrix) (o : Orientation) {a b c : G} (h : Oriented m o a b c) :
    let z := EFEFullPrime.strippedColumn (fullPattern m) a c
    let s := frameSign m 1 o.delta
    let t := frameSign m 2 o.eps
    let v := frameSign m 3 o.eta
    proj (b^4) (errorPlus z s t)=0 ∧ proj (b^4) (errorMinus z s v)=0 := by
  have hw : Signed o (offset (column m a b c 0)) (offset (column m a b c 1))
      (offset (column m a b c 2)) (offset (column m a b c 3)) := by
    rw [columns_eq]
    exact h
  obtain ⟨E,F⟩ := hw
  have S0 : stripSign m 0=1 := by cases m <;> rfl
  simp only [Int.cast_id,weighted_offset,S0,one_mul] at E F
  dsimp only
  constructor
  · rw [projection_plus,frameSign_value m 1 o.delta _ o.delta_sq,frameSign_value m 2 o.eps _ o.eps_sq]
    linear_combination -o.eps*E-
      (proj (b^4) (EFEFullPrime.strippedColumn (fullPattern m) a c 0)+
        o.delta*stripSign m 1*proj (b^4) (EFEFullPrime.strippedColumn (fullPattern m) a c 1))*o.eps_sq
  · rw [projection_minus,frameSign_value m 1 o.delta _ o.delta_sq,frameSign_value m 3 o.eta _ o.eta_sq]
    linear_combination -o.eta*F-
      (proj (b^4) (EFEFullPrime.strippedColumn (fullPattern m) a c 0)-
        o.delta*stripSign m 1*proj (b^4) (EFEFullPrime.strippedColumn (fullPattern m) a c 1))*o.eta_sq

private theorem proj_coords (b c : G) : proj b c=b.re*c.im-b.im*c.re := by
  simp [proj,Zsqrtd.im_mul,sub_eq_add_neg]

private theorem determinant_zero {B S T : G} (nz : B≠0)
    (h : proj B S=0) (k : proj B T=0) : proj S T=0 := by
  simp only [proj_coords] at *
  have x : B.re*(S.re*T.im-S.im*T.re)=0 := by linear_combination S.re*k-T.re*h
  have y : B.im*(S.re*T.im-S.im*T.re)=0 := by linear_combination S.im*k-T.im*h
  rcases mul_eq_zero.mp x with hx|hx
  · rcases mul_eq_zero.mp y with hy|hy
    · exact (nz (by ext <;> simp_all)).elim
    · linear_combination hy
  · linear_combination hx

theorem signed_to_determinant (m : Matrix) (o : Orientation) {a b c : G}
    (h : Oriented m o a b c) (nonzero : b^4≠0) :
    let z := EFEFullPrime.strippedColumn (fullPattern m) a c
    proj (errorPlus z (frameSign m 1 o.delta) (frameSign m 2 o.eps))
      (errorMinus z (frameSign m 1 o.delta) (frameSign m 3 o.eta))=0 := by
  obtain ⟨S,T⟩ := signed_to_projections m o h
  exact determinant_zero nonzero S T

/-- The selected determinant witness for one and the same orientation
avoids the forbidden dyadic frame. -/
theorem signed_avoids_dyadic {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (ro : r%2=1) {a b c : G} (na : normZ a=(p:ℤ)) (nc : normZ c=(r:ℤ))
    (nonzero : b^4≠0) (first : Bool) (o : Orientation) :
    let m := if first then Matrix.first else Matrix.third
    let s := frameSign m 1 o.delta
    Oriented m o a b c →
      ¬ (frameSign m 2 o.eps=EFEDyadicFactor.plusSign first s ∧
        frameSign m 3 o.eta=EFEDyadicFactor.minusSign first s) := by
  dsimp only
  intro h signs
  have ao : Odd (normZ a) := by rw [na,Int.odd_iff]; exact_mod_cast po
  have co : Odd (normZ c) := by rw [nc,Int.odd_iff]; exact_mod_cast ro
  have det := signed_to_determinant (if first then .first else .third) o h nonzero
  dsimp only at det
  have eq : fullPattern (if first then Matrix.first else Matrix.third)=EFEDyadicFactor.pat first := by
    cases first <;> rfl
  rw [eq,signs.1,signs.2] at det
  exact EFEDyadicFactor.excluded hp hr pr po na nc ao co first _ det


/-- Both A triples with epsilon equal to delta and eta opposite are excluded. -/
theorem first_dyadic_signs_excluded {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (ro : r%2=1) {a b c : G} (na : normZ a=(p:ℤ)) (nc : normZ c=(r:ℤ))
    (nonzero : b^4≠0) (o : Orientation) (he : o.eps=o.delta) (hv : o.eta= -o.delta)
    (h : Oriented .first o a b c) : False := by
  apply signed_avoids_dyadic hp hr pr po ro na nc nonzero true o h
  have E : (o.delta-1)*(o.delta+1)=0 := by linear_combination o.delta_sq
  have D : o.delta=1 ∨ o.delta= -1 := by rcases mul_eq_zero.mp E with H|H <;> omega
  change frameSign .first 2 o.eps=EFEDyadicFactor.plusSign true (frameSign .first 1 o.delta) ∧
    frameSign .first 3 o.eta=EFEDyadicFactor.minusSign true (frameSign .first 1 o.delta)
  rcases D with D|D <;> rw [he,hv,D] <;> decide

/-- Both C triples with positive epsilon and eta are excluded. -/
theorem third_dyadic_signs_excluded {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (ro : r%2=1) {a b c : G} (na : normZ a=(p:ℤ)) (nc : normZ c=(r:ℤ))
    (nonzero : b^4≠0) (o : Orientation) (he : o.eps=1) (hv : o.eta=1)
    (h : Oriented .third o a b c) : False := by
  apply signed_avoids_dyadic hp hr pr po ro na nc nonzero false o h
  change frameSign .third 2 o.eps=false ∧ frameSign .third 3 o.eta=true
  rw [he,hv]
  decide

#print axioms first_dyadic_signs_excluded
#print axioms third_dyadic_signs_excluded


#print axioms full_columns_eq
#print axioms frameSign_value
#print axioms signed_to_determinant
#print axioms signed_avoids_dyadic
end ThreePrimeResidual.EFEExceptional

