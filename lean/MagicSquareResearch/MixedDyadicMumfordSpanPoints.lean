import MagicSquareResearch.MixedDyadicMumfordSpanNorm
import MagicSquareResearch.MixedDyadicMumfordSpanDisks

/-! Local norm parity for a primitive quadratic chart, including the split case. -/
namespace MagicSquareCenter.MixedDyadicMumfordSpan
open MixedDyadicDivisors MixedDyadicSquareclass Polynomial
open scoped QuadraticAlgebra
noncomputable section

def node (f : Factors) (o : Bool) : B (frame f o).m := (disk (frame f o)).choose
theorem node_at (f : Factors) (o : Bool) :
    (frame f o).intMap (1+2*node f o)=root f o := (disk (frame f o)).choose_spec.1
theorem node_red (f : Factors) (o : Bool) :
    base red _ (node f o)=algebraMap (ZMod 2) _ (digit o) := (disk (frame f o)).choose_spec.2

def abscissa (r : O) : Q := inc (1+2*r)
def line (f : Factors) (o : Bool) (r : O) : Local f o :=
  (frame f o).intMap (node f o-algebraMap O _ r)

theorem line_eq (f : Factors) (o : Bool) (r : O) :
    2*line f o r=root f o-algebraMap Q _ (abscissa r) := by
  rw [←node_at f o]
  simp [line,abscissa,map_sub,map_add,map_mul,(frame f o).intMap_const,coeffIn,map_ofNat]
  ring

theorem norm_line (f : Factors) (o : Bool) (r : O) :
    4*norm (frame f o) (line f o r)=(qfactor f o).eval (abscissa r) := by
  let C := frame f o
  have two : norm C 2=4 := by simpa only [map_ofNat,show (2:Q)^2=4 by norm_num] using norm_scalar C 2
  rw [←two,←map_mul,line_eq]
  change QuadraticAlgebra.norm (C.equiv _)=_
  rw [map_sub,C.equiv_root,C.equiv_base,qfactor_poly]
  simp [QuadraticAlgebra.norm_def,Chart.z,quad,C.coeff,C.constant,
    Algebra.algebraMap_eq_smul_one,map_pow,map_mul,map_sub,map_ofNat]
  ring

theorem line_nz (f : Factors) (o : Bool) (r : O) : line f o r≠0 := by
  intro H
  have eq := line_eq f o r
  rw [H,mul_zero,eq_comm,sub_eq_zero] at eq
  have E := congrArg (frame f o).equiv eq
  rw [(frame f o).equiv_root,(frame f o).equiv_base] at E
  have I := congrArg QuadraticAlgebra.im E
  simp [Chart.z,Algebra.algebraMap_eq_smul_one] at I
  cases o <;> norm_num [width] at I

theorem line_unit (f : Factors) (o : Bool) (r : O) (R : red r≠digit o) :
    (norm (frame f o) (line f o r)).valuation=0 := by
  rw [line,norm_int]
  apply val_unit
  apply unit_of_odd
  let t := node f o
  have E : intValue (-r) 1 0 t=t-algebraMap O _ r := by simp [intValue,form,t]; ring
  rw [←E,norm_reduces (node_red f o)]
  rw [map_neg,map_one,map_zero]
  exact (by decide : ∀ a d : ZMod 2, a≠d → (form (-a) 1 0 d)^2≠0) _ _ R

/-- At each dyadic zero of a split chart, y²=xFG forces the two factor
norm valuations to have the same parity. The opposite disk has valuation zero. -/
theorem point_even (f : Factors) (r : O) {y : Q}
    (Y : y^2=abscissa r*quartic (abscissa r)) (o : Bool) :
    Even (norm (frame f o) (line f o r)).valuation := by
  let a := norm (frame f true) (line f true r)
  let b := norm (frame f false) (line f false r)
  have A : a≠0 := norm_nz _ (line_nz f true r)
  have B' : b≠0 := norm_nz _ (line_nz f false r)
  have X : IsUnit (1+2*r : O) := unit_of_odd (by simp [map_ofNat,show (2:ZMod 2)=0 by decide])
  have nx : abscissa r≠0 := (X.map inc).ne_zero
  have VX : (abscissa r).valuation=0 := val_unit X
  have F : 4*a=f.F.eval (abscissa r) := norm_line f true r
  have G : 4*b=f.G.eval (abscissa r) := norm_line f false r
  have P := congrArg (eval (abscissa r)) f.product
  simp only [eval_mul] at P
  have D : quartic (abscissa r)=(4*a)*(4*b) := by
    rw [F,G]; simpa [quartic] using P.symm
  rw [D] at Y
  have V := congrArg Padic.valuation Y
  have four : (4:Q).valuation=2 := by
    rw [show (4:Q)=2^2 by norm_num,Padic.valuation_pow,show (2:Q).valuation=1 from Padic.valuation_p]; decide
  have n4 : (4:Q)≠0 := by norm_num
  have nA := mul_ne_zero n4 A
  have nB := mul_ne_zero n4 B'
  rw [Padic.valuation_pow,Padic.valuation_mul nx (mul_ne_zero nA nB),
    Padic.valuation_mul nA nB,Padic.valuation_mul n4 A,Padic.valuation_mul n4 B',four,VX] at V
  norm_num only [Nat.cast_ofNat,zero_add] at V
  have choice : a.valuation=0 ∨ b.valuation=0 := by
    by_cases h : red r=digit true
    · exact Or.inr (line_unit f false r (by rw [h]; decide))
    · exact Or.inl (line_unit f true r h)
  cases o
  · change Even b.valuation; rcases choice with H|H
    · exact ⟨y.valuation-2,by omega⟩
    · rw [H]; exact ⟨0,by simp⟩
  · change Even a.valuation; rcases choice with H|H
    · rw [H]; exact ⟨0,by simp⟩
    · exact ⟨y.valuation-2,by omega⟩

def atNode (f : Factors) (o : Bool) (a b c : O) : Local f o :=
  (frame f o).intMap (intValue a b c (node f o))

theorem primitive_even (f : Factors) (a b c : O) (prim : red a=1 ∨ red b=1 ∨ red c=1)
    (points : ∀ r : O, form a b c r=0 → ∃ y : Q, y^2=abscissa r*quartic (abscissa r)) :
    ∃ o, Even (norm (frame f o) (atNode f o a b c)).valuation := by
  by_cases hit : ∃ o, form (red a) (red b) (red c) (digit o)≠0
  · obtain ⟨o,H⟩ := hit
    refine ⟨o,?_⟩
    rw [atNode,norm_int,val_unit (unit_of_odd (by rw [norm_reduces (node_red f o)]; exact pow_ne_zero 2 H))]
    exact ⟨0,by simp⟩
  push Not at hit
  obtain ⟨r,s,_,_,U,B',A⟩ := split_disks prim (hit true) (hit false)
  have K (x : O) : form a b c x=c*(x-r)*(x-s) := by rw [form,A,B']; ring
  obtain ⟨yr,Yr⟩ := points r (by simp [K])
  obtain ⟨ys,Ys⟩ := points s (by simp [K])
  let C := frame f true
  have eq : atNode f true a b c=algebraMap Q _ (inc c)*line f true r*line f true s := by
    unfold atNode line
    rw [show algebraMap Q (Local f true) (inc c)=C.intMap (algebraMap O _ c) from (C.intMap_const c).symm]
    rw [←map_mul,←map_mul]
    congr 1
    simp [intValue,form,A,B']; ring
  refine ⟨true,?_⟩
  rw [eq,map_mul,map_mul,norm_scalar]
  have N0 : inc c≠0 := (U.map inc).ne_zero
  have NR := norm_nz C (line_nz f true r)
  have NS := norm_nz C (line_nz f true s)
  rw [Padic.valuation_mul (mul_ne_zero (pow_ne_zero 2 N0) NR) NS,
      Padic.valuation_mul (pow_ne_zero 2 N0) NR,Padic.valuation_pow]
  exact ((even_two.mul_right _).add (point_even f r Yr true)).add (point_even f s Ys true)

#print axioms point_even
#print axioms primitive_even
end
end MagicSquareCenter.MixedDyadicMumfordSpan
