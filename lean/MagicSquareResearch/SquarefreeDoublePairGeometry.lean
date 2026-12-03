import MagicSquareResearch.SquarefreeDoublePairRows
import MagicSquareResearch.EdgeEdgeProgressionPhysical

/-! Exact paired-product and projection restrictions for the 1:1:2:2 normal. -/
namespace MagicSquareCenter.SquarefreeDoublePair

open GlobalQuartet GlobalQuartet.EdgeEdgeProgression
open ThreePrimeResidual ThreePrimeResidual.Physical
open MagicSquareCenter.GaussianWords (weight)
open SquarefreeDenseBlocks (polarity)
open scoped BigOperators

/-- The normalized rational projection of the pairs with weights two and one. -/
structure PairData (u v x y : ℚ) where
  r : ℚ
  t : ℚ
  s : ℚ
  rne : r≠0
  tne : t≠0
  circle : r^2+t^2=1
  high : u^2+2*r*u*v+v^2=t^2
  low : x^2+2*s*x*y+y^2=4*r^2*t^2
  sign : s=2*r^2-1 ∨ s= -(2*r^2-1)

private theorem pair (X Y u v : ℚ) (hx : X^2+u^2=1) (hy : Y^2+v^2=1) :
    let r := X*Y-u*v
    let t := X*v+u*Y
    r^2+t^2=1 ∧ u^2+2*r*u*v+v^2=t^2 := by
  dsimp only
  constructor
  · linear_combination (Y^2+v^2)*hx+hy
  · linear_combination -v^2*hx-u^2*hy

private theorem abs_ne_axis {u v r : ℚ} (apart : |u|≠|v|)
    (H : u^2+2*r*u*v+v^2=1-r^2) : r^2≠1 := by
  intro E
  have K : (r-1)*(r+1)=0 := by linear_combination E
  rcases mul_eq_zero.mp K with a|a
  · have R : r=1 := by linarith only [a]
    have sum : u+v=0 := by
      by_contra n
      nlinarith only [H,R,sq_pos_of_ne_zero n]
    exact apart (by rw [show u= -v by linarith only [sum],abs_neg])
  · have R : r= -1 := by linarith only [a]
    have diff : u-v=0 := by
      by_contra n
      nlinarith only [H,R,sq_pos_of_ne_zero n]
    exact apart (congrArg abs (sub_eq_zero.mp diff))

private theorem phase_conj {r t : ℚ} (n : r^2+t^2=1) :
    phase r t*phase r (-t)=1 := by
  rw [phase_mul]
  have R : r*r-t*(-t)=1 := by linear_combination n
  have I : r*(-t)+t*r=0 := by ring
  rw [R,I]
  simp [phase]

/-- A signed product with weights two and one gives the exact two bilinear
projection equations, irrespective of how either pair is placed. -/
theorem projected_pairs {U V X Y : ℂˣ} {u v x y : ℚ}
    (hu : Projects U u) (hv : Projects V v) (hx : Projects X x) (hy : Projects Y y)
    (apartH : |u|≠|v|) (apartL : |x|≠|y|)
    (rel : (X*Y)*(U*V)^2=1) : Nonempty (PairData u v x y) := by
  obtain ⟨U',U1,Ue⟩ := hu
  obtain ⟨V',V1,Ve⟩ := hv
  obtain ⟨X',X1,Xe⟩ := hx
  obtain ⟨Y',Y1,Ye⟩ := hy
  let r := U'*V'-u*v
  let t := U'*v+u*V'
  let s := X'*Y'-x*y
  let q := X'*y+x*Y'
  obtain ⟨Rn,Rh⟩ := pair U' V' u v U1 V1
  obtain ⟨Sn,Sl⟩ := pair X' Y' x y X1 Y1
  change r^2+t^2=1 at Rn
  change u^2+2*r*u*v+v^2=t^2 at Rh
  change s^2+q^2=1 at Sn
  change x^2+2*s*x*y+y^2=q^2 at Sl
  have relC := congrArg (fun z : ℂˣ => (z:ℂ)) rel
  have E : phase s q*(phase r t)^2=1 ∨ phase s q*(phase r t)^2= -1 := by
    rcases Ue with Ue|Ue <;> rcases Ve with Ve|Ve <;>
      rcases Xe with Xe|Xe <;> rcases Ye with Ye|Ye <;>
      simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_one,Ue,Ve,Xe,Ye,
        neg_mul,mul_neg,neg_neg,neg_sq,phase_mul] at relC <;>
      first
      | exact Or.inl relC
      | exact Or.inr (neg_eq_iff_eq_neg.mp relC)
  have cancel : (phase r t)^2*(phase r (-t))^2=1 := by rw [←mul_pow,phase_conj Rn,one_pow]
  have recover : phase s q=(phase s q*(phase r t)^2)*(phase r (-t))^2 := by
    rw [mul_assoc,cancel,mul_one]
  have S : s=2*r^2-1 ∨ s= -(2*r^2-1) := by
    rcases E with e|e
    · left
      rw [e,one_mul,phase_sq] at recover
      have re := congrArg Complex.re recover
      simp only [phase_re,neg_sq] at re
      have h : s=r^2-t^2 := by exact_mod_cast re
      linarith only [h,Rn]
    · right
      rw [e,neg_one_mul,phase_sq] at recover
      have re := congrArg Complex.re recover
      simp only [phase_re,Complex.neg_re,neg_sq,←Rat.cast_neg] at re
      have h : s= -(r^2-t^2) := by exact_mod_cast re
      linarith only [h,Rn]
  have R0 : r≠0 := by
    intro z
    have ss : s^2=1 := by rcases S with K|K <;> rw [K,z] <;> norm_num
    exact abs_ne_axis apartL (by linarith only [Sn,Sl]) ss
  have T0 : t≠0 := by
    intro z
    exact abs_ne_axis (r:=r) apartH (by linarith only [Rn,Rh]) (by rw [z] at Rn; linarith only [Rn])
  refine ⟨⟨r,t,s,R0,T0,Rn,Rh,?_,S⟩⟩
  have same : s^2=(2*r^2-1)^2 := by
    rcases S with e|e
    · rw [e]
    · rw [e,neg_sq]
  rw [same] at Sn
  linear_combination Sl+Sn-4*r^2*Rn

private theorem normalized_circle {c d r t : ℚ} (R : r≠0) (T : t≠0)
    (eq : r^2*c^2+t^2*d^2=r^2*t^2) :
    (c/t)^2+(d/r)^2=1 := by
  field_simp
  linear_combination eq

private theorem corners_positive {a b r t : ℚ} (bn : b≠0) (R : r≠0) (T : t≠0)
    (n : r^2+t^2=1) (high : a^2+2*r*a*b+b^2=t^2)
    (low : (a+b)^2+2*(2*r^2-1)*(a+b)*(a-b)+(a-b)^2=4*r^2*t^2) :
    IsSquare (1-4*r^2*(1-r^2)^2) := by
  have e : r^2*a^2+t^2*b^2=r^2*t^2 := by linear_combination low/4+b^2*n
  let A := a/t
  let B := b/r
  have C : A^2+B^2=1 := normalized_circle R T e
  have ab : a=A*t := (div_mul_cancel₀ _ T).symm
  have bb : b=B*r := (div_mul_cancel₀ _ R).symm
  have B0 : B≠0 := div_ne_zero bn R
  rw [ab,bb] at high
  have K : (2*r^2-1)*B+2*r^2*t*A=0 := by
    apply mul_right_cancel₀ B0
    linear_combination high-t^2*C+B^2*n
  let q := (2*r^2-1)*A-2*r^2*t*B
  have Q : q^2=1-4*r^2*(1-r^2)^2 := by
    dsimp [q]
    linear_combination ((2*r^2-1)^2+(2*r^2*t)^2)*C-K*( (2*r^2-1)*B+2*r^2*t*A) +
      (4*r^4)*n
  exact (isSquare_iff_exists_sq _).mpr ⟨q,Q.symm⟩

/-- Both signs when the doubled pair consists of the two corners. -/
theorem corners_square {a b : ℚ} (an : a≠0) (bn : b≠0) (P : PairData a b (a+b) (a-b)) :
    IsSquare (1-4*P.r^2*(1-P.r^2)^2) := by
  rcases P.sign with e|e
  · exact corners_positive bn P.rne P.tne P.circle P.high (by simpa only [e] using P.low)
  · apply corners_positive an P.rne P.tne P.circle (a:=b) (b:=a)
    · linear_combination P.high
    · have h := P.low
      rw [e] at h
      linear_combination h

private theorem edges_positive {c d r t : ℚ} (dn : d≠0) (R : r≠0) (T : t≠0)
    (n : r^2+t^2=1) (high : c^2+2*r*c*d+d^2=t^2)
    (low : ((c+d)/2)^2+2*(2*r^2-1)*((c+d)/2)*((c-d)/2)+((c-d)/2)^2=4*r^2*t^2) :
    IsSquare (16*r^4-15*r^2+3) := by
  have e : r^2*(c/2)^2+t^2*(d/2)^2=r^2*t^2 := by
    linear_combination low/4+d^2*n/4
  let A := (c/2)/t
  let B := (d/2)/r
  have C : A^2+B^2=1 := normalized_circle R T e
  have ca : c=2*A*t := by have H := div_mul_cancel₀ (c/2) T; change A*t=c/2 at H; linarith only [H]
  have db : d=2*B*r := by have H := div_mul_cancel₀ (d/2) R; change B*r=d/2 at H; linarith only [H]
  have B0 : B≠0 := div_ne_zero (div_ne_zero dn (by decide)) R
  rw [ca,db] at high
  have Q : 3*t^2*A^2+8*r^2*t*A*B+(4*r^2-t^2)*B^2=0 := by
    linear_combination high-t^2*C
  refine (isSquare_iff_exists_sq _).mpr ⟨(3*t*A+4*r^2*B)/B,?_⟩
  field_simp
  linear_combination -3*Q-3*B^2*n

/-- Both signs when the doubled pair consists of the two edges. -/
theorem edges_square {a b : ℚ} (cn : a+b≠0) (dn : a-b≠0)
    (P : PairData (a+b) (a-b) a b) : IsSquare (16*P.r^4-15*P.r^2+3) := by
  let c := a+b
  let d := a-b
  have A : (c+d)/2=a := by dsimp [c,d]; ring
  have B : (c-d)/2=b := by dsimp [c,d]; ring
  rcases P.sign with e|e
  · apply edges_positive (c:=c) (d:=d) dn P.rne P.tne P.circle P.high
    rw [A,B,←e]
    exact P.low
  · apply edges_positive (c:=d) (d:=c) cn P.rne P.tne P.circle
    · linear_combination P.high
    · have A' : (d+c)/2=a := by rw [add_comm]; exact A
      have B' : (d-c)/2= -b := by dsimp [c,d]; ring
      rw [A',B']
      have h := P.low
      rw [e] at h
      linear_combination h

/-- The mixed pair is normalized to the first corner and the sum edge.
The two relative product signs give a quartic square test or an exact slope. -/
theorem mixed_condition {a b : ℚ} (an : a≠0) (bn : b≠0)
    (P : PairData a (a+b) b (a-b)) :
    let r := P.r
    (P.s=2*r^2-1 ∧ IsSquare (4*r^4-12*r^3-15*r^2+12*r+12)) ∨
    (P.s= -(2*r^2-1) ∧ (1-8*r^2*(1+r))*a=4*r^2*(2*r+3)*b) := by
  dsimp only
  let r := P.r
  let A := 1-8*r^2*(1+r)
  have hh := P.high
  have ll := P.low
  rcases P.sign with e|e
  · left
    refine ⟨e,?_⟩
    rw [e] at ll
    let B := -2-2*r^2-4*r^3
    let C := 4-8*r^2
    have Q : A*a^2+2*B*a*b+C*b^2=0 := by dsimp [A,B,C,r]; linear_combination ll-4*P.r^2*hh
    have disc : B^2-A*C=4*r^2*(4*r^4-12*r^3-15*r^2+12*r+12) := by dsimp [A,B,C]; ring
    refine (isSquare_iff_exists_sq _).mpr ⟨(A*a+B*b)/(2*r*b),?_⟩
    have d0 : 2*r*b≠0 := mul_ne_zero (mul_ne_zero (by decide) P.rne) bn
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 2 d0)).mpr
    linear_combination -A*Q-b^2*disc
  · right
    refine ⟨e,?_⟩
    rw [e] at ll
    apply mul_right_cancel₀ an
    change (A*a)*a=(4*r^2*(2*r+3)*b)*a
    dsimp [A,r]
    linear_combination ll-4*P.r^2*hh

#print axioms projected_pairs
#print axioms corners_square
#print axioms edges_square
#print axioms mixed_condition
end MagicSquareCenter.SquarefreeDoublePair
