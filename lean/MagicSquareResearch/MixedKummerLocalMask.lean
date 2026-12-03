import MagicSquareResearch.MixedKummerGlobal
import MagicSquareResearch.MixedDyadicSquareclass

/-! Local membership for the actual Mumford value constrains its global mask. -/
namespace MagicSquareCenter.MixedKummerNorm
open Polynomial MixedKummerReal MixedDyadicSquareclass MixedDyadicDivisors
noncomputable section

/-- The same product of local divisor classes must agree in both factors. -/
def localRowsContain (f : Factors) (u : ℚ[X]) (l : Fin 16) : Prop :=
  ∀ o : Bool, IsSquare (globalEval f o (mumfordValue u)*choose4 l (rowValues f (root f o)))

private theorem choose_named (f : Factors) (o : Bool) (m : BitVec 4) :
    choose4 m.toFin (fun i => globalEval f o (named i))=
      globalEval f o (maskRepresentative dyadicGenerator m) := by
  let g := globalEval f o
  have map_choose (v : Fin 4 → MixedQuarticOrder.K) :
      choose4 m.toFin (fun i => g (v i))=g (choose4 m.toFin v) := by
    cases a : m.toFin.val.testBit 0 <;> cases b : m.toFin.val.testBit 1 <;>
      cases c : m.toFin.val.testBit 2 <;> cases d : m.toFin.val.testBit 3 <;>
      simp only [choose4,a,b,c,d,Bool.false_eq_true,if_false,if_true,map_mul,map_one]
  exact map_choose named

/-- The sole local premise concerns the evaluated pair itself. The norm,
global representative and both sign conditions come from the Mumford equations. -/
theorem four_mumford_masks (f : Factors) {u v : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2)
    (divides : u∣MixedKummerReal.curve ℚ-v^2) (l : Fin 16) (L : localRowsContain f u l) :
    ∃ (m : BitVec 4) (q : MixedQuarticOrder.K), q≠0 ∧
      maskRepresentative dyadicGenerator m=mumfordValue u*q^2 ∧
      (m=0 ∨ m=3 ∨ m=4 ∨ m=7) ∧
      MixedDescentImage.dyadicImage (BitVec.ofNat 4 l.val)=MixedDescentImage.globalImage m := by
  obtain ⟨m,q,n,E,sign⟩ := mumford_global_mask M deg divides
  have C : Compatible f m.toFin l := by
    intro o
    rw [choose_named,E,map_mul,map_pow,mul_right_comm]
    exact (L o).mul (IsSquare.sq _)
  have hits := (compatible_iff f m.toFin l).mp C
  have table : ∀ (m : BitVec 4) (l : Fin 16), maskMatch m.toFin l=true →
      (m.getLsbD 3=false → m.getLsbD 0=m.getLsbD 1) →
      (m=0 ∨ m=3 ∨ m=4 ∨ m=7) ∧
      MixedDescentImage.dyadicImage (BitVec.ofNat 4 l.val)=MixedDescentImage.globalImage m := by
    decide +kernel
  exact ⟨m,q,n,E,table m l hits sign⟩

/-- For a named global representative it suffices to rule out the last
generator: each of the eight unit masks has a certified local representative. -/
theorem localRows_of_unit_mask (f : Factors) {m : BitVec 4} {u : ℚ[X]} {q : MixedQuarticOrder.K}
    (unitMask : m.getLsbD 3=false) (qn : q≠0)
    (E : maskRepresentative dyadicGenerator m=mumfordValue u*q^2) :
    ∃ l, localRowsContain f u l := by
  have bound : ∀ b : BitVec 4, b.getLsbD 3=false → b.toFin.val<8 := by decide +kernel
  obtain ⟨l,H⟩ := (global_masks f m.toFin).mpr (bound m unitMask)
  refine ⟨l,fun o => ?_⟩
  have h := H o
  rw [choose_named,E,map_mul,map_pow,mul_right_comm] at h
  have nz : globalEval f o q≠0 := (_root_.map_ne_zero _).mpr qn
  simpa [pow_ne_zero 2 nz] using h.div (IsSquare.sq (globalEval f o q))

#print axioms localRows_of_unit_mask

#print axioms four_mumford_masks
end
end MagicSquareCenter.MixedKummerNorm
