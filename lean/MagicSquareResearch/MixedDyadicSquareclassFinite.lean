import MagicSquareResearch.MixedDyadicSquareclassResidues
import MagicSquareResearch.MixedDyadicSquareclassHensel

/-! Finite unit-square tests in the ramified factors and the matching masks. -/
namespace MagicSquareCenter.MixedDyadicSquareclass
open MixedDyadicDivisors
open scoped QuadraticAlgebra
noncomputable section

def m8 (own : Bool) : ZMod 8 := if own then 6 else 7
def certAtom (own : Bool) (i : Fin 9) : B (m8 own) := ⟨(residues own i).1,(residues own i).2⟩

def choose4 {A : Type*} [Monoid A] (n : Fin 16) (v : Fin 4 → A) : A :=
  (if n.val.testBit 0 then v 0 else 1)*(if n.val.testBit 1 then v 1 else 1)*
  (if n.val.testBit 2 then v 2 else 1)*(if n.val.testBit 3 then v 3 else 1)

def localPart {A : Type*} [Monoid A] (v : Fin 9 → A) : Fin 4 → A := ![v 0,v 1,v 2,v 3]
def globalPart {A : Type*} [Monoid A] (v : Fin 9 → A) : Fin 4 → A := ![v 4,v 5,v 6,v 7*v 8]
def combined {A : Type*} [Monoid A] (v : Fin 9 → A) (g l : Fin 16) :=
  choose4 g (globalPart v)*choose4 l (localPart v)

theorem map_combined {A B' : Type*} [Monoid A] [Monoid B'] (φ : A →* B')
    (v : Fin 9 → A) (g l : Fin 16) : φ (combined v g l)=combined (fun i => φ (v i)) g l := by
  simp [combined,choose4,globalPart,localPart,map_mul,apply_ite φ,map_one]

/-- A unit square has one of four coordinate pairs in each of the two finite rings. -/
def passes (own : Bool) (x : B (m8 own)) : Bool :=
  if own then
    (x.re==1 && (x.im==0 || x.im==4)) || (x.re==7 && (x.im==2 || x.im==6))
  else
    (x.im==0 && (x.re==1 || x.re==7)) || (x.im==4 && (x.re==5 || x.re==3))

private theorem pos_table : ∀ (own : Bool) (a b : ZMod 8),
    passes own ⟨a,b⟩=true → (∃ (r s : ZMod 8), a=r^2+m8 own*s^2 ∧ b=2*r*s) ∧
    IsUnit (a^2-m8 own*b^2) := by decide +kernel

theorem passes_square {own : Bool} (x : B (m8 own)) (H : passes own x=true) : IsSquare x ∧ IsUnit x := by
  obtain ⟨⟨r,s,R,S⟩,U⟩ := pos_table own x.re x.im H
  refine ⟨(isSquare_iff_exists_sq _).mpr ⟨⟨r,s⟩,?_⟩,?_⟩
  · ext <;> simp [pow_two] <;> first | linear_combination R | linear_combination S
  · apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    convert U using 1
    simp [QuadraticAlgebra.norm_def]; ring

private theorem neg_table : ∀ (own : Bool) (r s : ZMod 8),
    let a := r^2+m8 own*s^2
    let b := 2*r*s
    passes own ⟨a,b⟩=true ∨ (a^2-m8 own*b^2).val%4=0 := by decide +kernel

theorem square_passes {own : Bool} (x : B (m8 own)) (H : IsSquare x) :
    passes own x=true ∨ (x.re^2-m8 own*x.im^2).val%4=0 := by
  obtain ⟨r,rfl⟩ := H.exists_sq
  have eq : r^2=(⟨r.re^2+m8 own*r.im^2,2*r.re*r.im⟩ : B (m8 own)) := by ext <;> simp [pow_two] <;> ring
  rw [eq]; exact neg_table own r.re r.im

/-- Replacing the two uniformizer generators by their product yields this lookup
table of eight columns. The proof compares it with the original nine integral residues. -/
def small (own : Bool) : Fin 8 → ZMod 8 × ZMod 8 :=
  if own then ![(3,4),(7,4),(3,0),(3,4),(7,0),(5,4),(7,4),(4,1)]
  else ![(5,0),(1,0),(1,0),(4,3),(7,0),(3,0),(0,5),(5,7)]

def smallAtom (own : Bool) (i : Fin 8) : B (m8 own) := ⟨(small own i).1,(small own i).2⟩
def smallRows (own : Bool) : Fin 4 → B (m8 own) := fun i => smallAtom own i.castSucc.castSucc.castSucc.castSucc
def smallGlobals (own : Bool) : Fin 4 → B (m8 own) := fun i => smallAtom own (i.natAdd 4)
def smallProduct (own : Bool) (g l : Fin 16) := choose4 g (smallGlobals own)*choose4 l (smallRows own)

theorem small_spec : ∀ (own : Bool) (i : Fin 4),
    localPart (certAtom own) i=smallRows own i ∧ globalPart (certAtom own) i=smallGlobals own i := by
  decide +kernel

theorem small_product (own : Bool) (g l : Fin 16) :
    combined (certAtom own) g l=smallProduct own g l := by
  have A : localPart (certAtom own)=smallRows own := funext (fun i => (small_spec own i).1)
  have B' : globalPart (certAtom own)=smallGlobals own := funext (fun i => (small_spec own i).2)
  rw [combined,A,B']; rfl

/-- Binary masks use low bits first in both ordered lists. -/
def maskMatch (g l : Fin 16) : Bool :=
  decide (g.val<8) && l.val==(![0,2,3,1,11,9,8,10,0,0,0,0,0,0,0,0] : Fin 16 → ℕ) g

set_option maxHeartbeats 1500000 in
theorem finite_comparison : ∀ g l : Fin 16,
    ((passes true (smallProduct true g l) && passes false (smallProduct false g l))=maskMatch g l) ∧
    ∀ o : Bool, (let x := smallProduct o g l; (x.re^2-m8 o*x.im^2).val%4≠0) := by decide +kernel

/-- The factor piOne*piTwo is detected already by the norm modulo four after
removing the displayed square multipliers from all eight evaluations. -/
theorem norm_residues : ∀ (o : Bool) (g l : Fin 16),
    let x := smallProduct o g l
    let n := (x.re^2-m8 o*x.im^2).val
    if g.val<8 then n%2=1 else n%4=2 := by decide +kernel

#print axioms norm_residues
#print axioms finite_comparison
end
end MagicSquareCenter.MixedDyadicSquareclass
