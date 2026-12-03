import MagicSquareResearch.MixedDyadicSquareclass
import MagicSquareResearch.MixedKummerGlobal

/-! Norm parity of the four named generators in each of the exact dyadic factors. -/
namespace MagicSquareCenter.MixedDyadicMumfordSpan
open MixedDyadicDivisors MixedDyadicSquareclass MixedKummerReal MixedKummerNorm
noncomputable section

def frame (f : Factors) (o : Bool) : Chart f o := (chart_exists f o).some
def norm {f : Factors} {o : Bool} (C : Chart f o) : Local f o →* Q :=
  QuadraticAlgebra.norm.comp C.equiv.toMonoidHom

theorem norm_nz {f : Factors} {o : Bool} (C : Chart f o) {x : Local f o} (h : x≠0) :
    norm C x≠0 := ((isUnit_iff_ne_zero.mpr h).map (norm C)).ne_zero

theorem norm_scalar {f : Factors} {o : Bool} (C : Chart f o) (x : Q) :
    norm C (algebraMap Q _ x)=x^2 := by
  change QuadraticAlgebra.norm (C.equiv _)=_
  rw [C.equiv_base]
  exact QuadraticAlgebra.norm_algebraMap _

theorem norm_int {f : Factors} {o : Bool} (C : Chart f o) (t : B C.m) :
    norm C (C.intMap t)=inc (QuadraticAlgebra.norm t) := by
  change QuadraticAlgebra.norm (C.equiv (C.equiv.symm _))=_
  rw [C.equiv.apply_symm_apply]
  simp [QuadraticAlgebra.norm_def,base]

theorem val_unit {x : O} (h : IsUnit x) : (inc x).valuation=0 := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h
  have E := congrArg PadicInt.valuation hv
  rw [PadicInt.valuation_mul h.ne_zero (right_ne_zero_of_mul_eq_one hv),PadicInt.valuation_one] at E
  change (x:Q).valuation=0
  rw [PadicInt.valuation_coe]
  omega

theorem val_two {x : O} (h : (mod8 x).val%4=2) : (inc x).valuation=1 := by
  let k := (mod8 x).val
  have L : k<8 := (mod8 x).val_lt
  have E : mod8 x=mod8 (k:O) := by simp [k]
  obtain ⟨d,D⟩ := res_dvd E
  have K : k=2 ∨ k=6 := by change k%4=2 at h; omega
  have work (a : O) (R : red a=1) (H : x=2*a) : (inc x).valuation=1 := by
    have U := unit_of_odd (R ▸ one_ne_zero)
    rw [H,map_mul,map_ofNat,Padic.valuation_mul (by norm_num) ((U.map inc).ne_zero),
      val_unit U,add_zero]
    exact Padic.valuation_p
  rcases K with eq|eq
  · rw [eq] at D
    apply work (1+4*d) (by simp [map_ofNat,show (4:ZMod 2)=0 by decide])
    linear_combination D
  · rw [eq] at D
    apply work (3+4*d) (by simp [map_ofNat,show (4:ZMod 2)=0 by decide]; decide)
    linear_combination D

private def rn (o : Bool) (i : Fin 9) : ZMod 8 :=
  (residues o i).1^2-m8 o*(residues o i).2^2

private theorem high_residue : ∀ (o : Bool) (m : BitVec 4), m.getLsbD 3=true →
    (choose4 m.toFin (globalPart (rn o))).val%4=2 := by decide +kernel

theorem named_odd (f : Factors) (o : Bool) (C : Chart f o) (m : BitVec 4) (hi : m.getLsbD 3=true) :
    (norm C (globalEval f o (maskRepresentative dyadicGenerator m))).valuation=1 := by
  obtain ⟨t,T⟩ := C.integral_reps
  have global (i : Fin 4) : globalEval f o (named i)=C.intMap (globalPart t i) := by
    have A (i : Fin 9) (B1 : i≠2) (B2 : i≠3) : atoms f o i=C.intMap (t i) := by
      have B0 : (i==3)=false := beq_eq_false_iff_ne.mpr B2
      simpa [numerFactor,denomFactor,B0,B1,B2] using C.normalized (T i).1
    rw [←atoms_named f o i]
    fin_cases i <;> simp [globalPart,A 4 (by decide) (by decide),A 5 (by decide) (by decide),A 6 (by decide) (by decide),
      A 7 (by decide) (by decide),A 8 (by decide) (by decide)]
  have residues_norm (i : Fin 9) : mod8 (QuadraticAlgebra.norm (t i))=rn o i := by
    simp [QuadraticAlgebra.norm_def,rn,C.rad_residue,(T i).2.1,(T i).2.2,pow_two,mul_assoc]
  let w := choose4 m.toFin (globalPart t)
  have pick {A B' : Type} [Monoid A] [Monoid B'] (g : A →* B') (v : Fin 4 → A) :
      g (choose4 m.toFin v)=choose4 m.toFin (fun i => g (v i)) := by
    simp [choose4,apply_ite g,map_one,map_mul]
  have E : globalEval f o (maskRepresentative dyadicGenerator m)=C.intMap w := by
    rw [show C.intMap w=choose4 m.toFin (fun i => C.intMap (globalPart t i)) from
      pick C.intMap.toMonoidHom _]
    simp_rw [←global]
    exact pick (globalEval f o).toMonoidHom named
  rw [E,norm_int]
  apply val_two
  let p := mod8.toMonoidHom.comp (QuadraticAlgebra.norm (a:=C.m) (b:=0))
  have W : mod8 (QuadraticAlgebra.norm w)=choose4 m.toFin (globalPart (rn o)) := by
    change p (choose4 m.toFin _)=_
    rw [pick p]
    congr 1
    funext i
    fin_cases i <;> simp [p,globalPart,map_mul,residues_norm]
  rw [W]
  exact high_residue o m hi

#print axioms named_odd
end
end MagicSquareCenter.MixedDyadicMumfordSpan
