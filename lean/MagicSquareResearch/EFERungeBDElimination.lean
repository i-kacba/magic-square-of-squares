import MagicSquareResearch.EFERungeBDLocal
import MagicSquareResearch.EFERungeBDSieve
import MagicSquareResearch.EFERungeDyadicSums
import MagicSquareResearch.EFERungeReciprocalAxes

/-! Exclusion of the two physical phase determinants and their exact layouts. -/
namespace ThreePrimeResidual.EFERungeBD

open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers

private theorem split_mod_four {p : ℕ} (hp : p.Prime) (po : p%2 = 1) {a : G} (na : normZ a = p) :
    p%4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := ZMod p
  obtain ⟨P⟩ := component hp po na
  let f : ZMod (p^2) →+* R := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) R
  let g : G →+* R := f.comp P.f
  let J : G := ⟨0,1⟩
  have e : g J ^ 2 = -1 := by rw [←map_pow, show J^2 = -1 by decide, map_neg, map_one]
  have sq : IsSquare (-1 : R) := ⟨g J, by simpa [pow_two] using e.symm⟩
  have ne3 := ZMod.exists_sq_eq_neg_one_iff.mp sq
  omega

theorem no_physical_determinant (d s t v : Bool) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pr : p ≠ r) (po : p%2 = 1) (ro : r%2 = 1) {a c : G} (na : normZ a = p) (nc : normZ c = r) :
    EFECoordinate.determinant (if d then .D else .B) a c s t v ≠ 0 := by
  intro det
  let h := functionTerms d (signed s 1) (signed t 1) (signed v 1)
  let H := half d (signed s 1) (signed t 1) (signed v 1)
  obtain ⟨z, Z, B⟩ := bounded_of_presentations hp hr pr po ro na nc h
    (presentation d (signed s 1) (signed t 1) (signed v 1)) (presentation_support d s t v)
    (physical_evaluation d s t v (generator_ne hp na) (generator_ne hr nc) det)
  have zi := (EFERunge.reciprocal_axes H a c).1 z Z
  have eq : z = (z.re:G) := by ext <;> simp [zi]
  have B' : z.re.natAbs ≤ valueMass d s t v := by
    rw [eq] at B
    change ‖GaussianInt.toComplex (z.re : G)‖ ≤ _ at B
    rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at B
    exact_mod_cast B
  have C : (64:G) ∣ z - ((valueAtOne d s t v:ℤ):G) :=
    (EFERunge.physical_congruences H hp hr po ro na nc).1 z Z
  obtain ⟨u, U⟩ := C
  have ic : (64:ℤ) ∣ z.re - valueAtOne d s t v := by
    refine ⟨u.re,?_⟩
    simpa [Zsqrtd.re_mul] using congrArg (fun z : G => z.re) U
  have E : eval (phase a) (phase c) h = emb (z.re:G) := Z.trans (congrArg emb eq)
  have ⟨P,R⟩ := boundary_divisors d s t v hp hr pr po ro na nc det E
  exact no_boundary_pair d s t v hp hr (split_mod_four hp po na) (split_mod_four hr ro nc) B' ic P R

/-- The conclusion concerns the concrete B/D column patterns and the two
exact signed offset-layout equations. -/
theorem no_layout (d : Bool) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p ≠ r) (po : p%2 = 1) (qo : q%2 = 1) (ro : r%2 = 1)
    {a b c : G} (na : normZ a = p) (nb : normZ b = q) (nc : normZ c = r) :
    let z := fun j => offset (EFEFullPrime.column (if d then .D else .B) a b c j)
    ¬ Layout (z 0) (z 1) (z 2) (z 3) := by
  dsimp only
  intro L
  have ao : Odd (normZ a) := by rw [na,Int.odd_iff]; exact_mod_cast po
  have co : Odd (normZ c) := by rw [nc,Int.odd_iff]; exact_mod_cast ro
  obtain ⟨s,t,v,det,_,_,_⟩ := (exact_frame hq qo (if d then .D else .B) nb ao co).mp L
  exact no_physical_determinant d s t v hp hr pr po ro na nc det

#print axioms no_physical_determinant
#print axioms no_layout

end ThreePrimeResidual.EFERungeBD
