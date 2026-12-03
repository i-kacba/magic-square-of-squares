import MagicSquareResearch.MixedKummerDuplicationBezout
import MagicSquareResearch.MixedKummerDuplicationBranch
import MagicSquareResearch.MixedKummerDuplicationOrdinary
import MagicSquareResearch.MixedMordellWeilPolynomial

/-! Specialization of the homogeneous Bézout identities to rational classes. -/
namespace MagicSquareCenter.MixedKummerDuplication
open MixedMordellWeil MixedCantorGeometry MixedMumfordNormal
noncomputable section

theorem bezout_vector (G : AffinePicard) (i : Fin 4) :
    ∑ j, (bezoutCoeffs (i,j)).eval (vector G)*(form j).eval (vector G)=(vector G i)^8 := by
  obtain ⟨le,H,_⟩ := reducedChart_spec G
  exact bezout_at _ (surface_chart H le) _

private def ordinateNorm (G : AffinePicard) : ℚ :=
  let A := reducedChart G
  let s := -A.u.coeff 1
  let p := A.u.coeff 0
  let a := A.v.coeff 0
  let b := A.v.coeff 1
  a^2+s*a*b+p*b^2

/-- The projective quartics evaluate to the double of every actual ideal class. -/
theorem agrees_all (G : AffinePicard) : agrees G := by
  obtain ⟨le,H,cl⟩ := reducedChart_spec G
  by_cases d : (reducedChart G).u.natDegree=2
  · by_cases n : ordinateNorm G=0
    · exact branch_of_zero_norm d n
    · apply ordinary_double d
      change 2*ordinateNorm G≠0
      exact mul_ne_zero (by norm_num) n
  · by_cases j : (reducedChart G).u.natDegree=1
    · exact theta_double j
    · have hU := (semi_degree_zero H (by omega)).1
      have g0 := semiClass_of_u_eq_one H hU
      rw [cl] at g0
      rw [g0]
      exact agrees_zero

/-- Flynn's four quartics and the explicit Bézout matrix for this quintic. -/
def duplicationCertificate : DuplicationCertificate where
  form := form
  degree := 4
  bezoutCoeffs := bezoutCoeffs
  homogeneous := bezout_homogeneous
  evaluates G := by
    obtain ⟨a,ha,e⟩ := agrees_all G
    refine ⟨a,ha,?_⟩
    funext j
    simpa only [form_eval,vector,Pi.smul_apply] using congrFun e j
  bezout := bezout_vector

#print axioms agrees_all
#print axioms bezout_vector
#print axioms duplicationCertificate
end
end MagicSquareCenter.MixedKummerDuplication
