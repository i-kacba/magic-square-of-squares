import MagicSquareResearch.MixedDyadicSquareclassResidues

/-! Identification of the normalized integral representatives with function evaluations
and the four named global elements in each exact factor field. -/
namespace MagicSquareCenter.MixedDyadicSquareclass
open MixedDyadicDivisors Polynomial
open scoped QuadraticAlgebra
noncomputable section

def named : Fin 4 → MixedQuarticOrder.K :=
  ![-1,MixedQuarticOrder.theta,(MixedQuarticOrder.eta:MixedQuarticOrder.K),
    (MixedQuarticOrder.piOne:MixedQuarticOrder.K)*MixedQuarticOrder.piTwo]

def coeffIn (f : Factors) (own : Bool) (x : O) : Local f own := algebraMap Q _ (inc x)

def atoms (f : Factors) (own : Bool) : Fin 9 → Local f own :=
  let z := root f own
  let e := globalEval f own
  let other := z^2+coeffIn f own (lead f (!own))*z+coeffIn f own (constTerm f (!own))
  ![-z,-124-z,(if own then -z else 1)*other,z^2-30*z-23,
    -1,z,e (MixedQuarticOrder.eta:MixedQuarticOrder.K),e (MixedQuarticOrder.piOne:MixedQuarticOrder.K),
    e (MixedQuarticOrder.piTwo:MixedQuarticOrder.K)]

theorem atoms_rows (f : Factors) (own : Bool) (i : Fin 4) :
    (![atoms f own 0,atoms f own 1,atoms f own 2,atoms f own 3] : Fin 4 → Local f own) i=
      rowValues f (root f own) i := by
  let z := root f own
  have nz : z≠0 := by
    intro h; have D := root_rel f own; change quartic z=0 at D; rw [h] at D; norm_num [quartic] at D
  have self : aeval z (qfactor f own)=0 := by simp [z,root]
  have v0 : value z 0= -z := by simp [value,Ne.symm nz]
  fin_cases i
  · exact v0.symm
  · rfl
  · change (if own then -z else 1)*(z^2+coeffIn f own (lead f (!own))*z+coeffIn f own (constTerm f (!own)))=
      if aeval z f.F=0 then -z*aeval z f.G else aeval z f.F
    cases own
    · change aeval z f.G=0 at self
      have n : aeval z f.F≠0 := fun h => (f.own_values h).2.2.1 self
      rw [if_neg n]; simp [Factors.F,quad,coeffIn,lead,constTerm,add_assoc]
    · change aeval z f.F=0 at self
      rw [if_pos self]; simp [Factors.G,quad,coeffIn,lead,constTerm,add_assoc]
  · rfl

theorem atoms_named (f : Factors) (own : Bool) (i : Fin 4) :
    (![atoms f own 4,atoms f own 5,atoms f own 6,atoms f own 7*atoms f own 8] : Fin 4 → Local f own) i=
      globalEval f own (named i) := by
  fin_cases i <;> simp [atoms,named,eval_theta]

private theorem global_form (f : Factors) (own : Bool) :
    let z := root f own
    let e := globalEval f own
    64*e MixedQuarticOrder.eta=5*z^3-81*z^2+659*z+409 ∧
    64*e MixedQuarticOrder.piOne=7*z^3-115*z^2+929*z+171 ∧
    32*e MixedQuarticOrder.piTwo= -z^3+17*z^2-135*z-9 := by
  simp only [MixedQuarticOrder.eta_formula,MixedQuarticOrder.piOne_formula,MixedQuarticOrder.piTwo_formula,
    map_div₀,map_add,map_sub,map_mul,map_neg,map_ofNat,map_pow,eval_theta]
  constructor
  · field_simp
  constructor <;> field_simp

def numerFactor {R : Type*} [CommRing R] (own : Bool) (j : R) (i : Fin 9) :=
  if !own && i==3 then 1+j else 1

def denomFactor (own : Bool) (i : Fin 9) : ℕ :=
  if i=2 then 2 else if i=3 then (if own then 2 else 4) else 1

private theorem raw_matches (f : Factors) (own : Bool) (j : Local f own) (i : Fin 9) :
    raw own (root f own) j (coeffIn f own (lead f (!own))) (coeffIn f own (constTerm f (!own))) i*
      (denomFactor own i:Local f own)^2=64*atoms f own i*(numerFactor own j i)^2 := by
  have ⟨E,P,R⟩ := global_form f own
  have R' : 64*(globalEval f own) MixedQuarticOrder.piTwo = 2*(-(root f own)^3+17*(root f own)^2-135*(root f own)-9) := by linear_combination 2*R
  cases own <;> fin_cases i <;>
    simp +decide [raw,atoms,numerFactor,denomFactor,E,P,R'] <;> ring

variable {f : Factors} {own : Bool}
def Chart.intMap (C : Chart f own) : B C.m →+* Local f own :=
  C.equiv.symm.toRingHom.comp (base inc C.m)

def Chart.j (C : Chart f own) : Local f own := C.intMap ⟨0,1⟩

theorem Chart.intMap_const (C : Chart f own) (r : O) :
    C.intMap (algebraMap O _ r)=coeffIn f own r := by
  change C.equiv.symm (base inc C.m (algebraMap O _ r))=_
  rw [base_const]
  apply C.equiv.injective
  rw [C.equiv.apply_symm_apply]; exact (C.equiv_base _).symm

theorem Chart.intMap_z (C : Chart f own) : C.intMap ⟨C.x,(width own:O)⟩=root f own := by
  apply C.equiv.injective
  change C.equiv (C.equiv.symm _) = C.equiv (root f own)
  rw [C.equiv.apply_symm_apply,C.equiv_root]
  ext <;> simp [base,Chart.z]

theorem Chart.intMap_input (C : Chart f own) (i : Fin 9) :
    C.intMap (C.input i)=raw own (root f own) C.j
        (coeffIn f own (lead f (!own))) (coeffIn f own (constTerm f (!own))) i := by
  unfold Chart.input rawAt
  rw [map_raw,C.intMap_z,C.intMap_const,C.intMap_const]; rfl

theorem Chart.numer_nonzero (C : Chart f own) (i : Fin 9) : numerFactor own C.j i≠0 := by
  unfold numerFactor
  split_ifs
  · intro h
    have H := congrArg C.equiv h
    have J : C.equiv C.j=(⟨0,1⟩:B (inc C.m)) := by
      change C.equiv (C.equiv.symm _) = _
      rw [C.equiv.apply_symm_apply]
      ext <;> simp [base]
    rw [map_add,map_one,map_zero,J] at H
    have I := congrArg QuadraticAlgebra.im H
    simp at I
  · exact one_ne_zero

theorem Chart.normalized (C : Chart f own) {i : Fin 9} {t : B C.m} (T : C.input i=64*t) :
    atoms f own i*(numerFactor own C.j i)^2=C.intMap t*(denomFactor own i:Local f own)^2 := by
  have H := congrArg C.intMap T
  rw [C.intMap_input,map_mul,map_ofNat] at H
  have M := raw_matches f own C.j i
  rw [H] at M
  linear_combination -M/64

#print axioms atoms_rows
#print axioms atoms_named
#print axioms Chart.normalized
end
end MagicSquareCenter.MixedDyadicSquareclass
