import MagicSquareResearch.MixedAbelFibreSum
import MagicSquareResearch.MixedAbelTraceSupportSheet

/-! The two sheets at the rational abscissa of the moving point. -/
namespace MagicSquareCenter.MixedAbelFibreSum
open Polynomial MixedCantorLog MixedCantorGeometry MixedAbelRelation MixedAbelTraceSupport
open MixedAbelGlobalResidue
open MixedAbelSpecialization (modelPolynomial)
open scoped PowerSeries LaurentSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Affine

theorem moving_fibre_ordinates {x y : ℚ} {z : Bool} (hx : inDisk z x) (xn : x≠0) :
    ∀ A ∈ [eleven,seed,pointChart x y,branch],
      (A.u.map (Rat.castHom K)).eval (x:K)=0 →
      (A.v.map (Rat.castHom K)).eval (x:K)=(y:K) := by
  obtain ⟨P⟩ := seed_pair
  obtain ⟨Q⟩ := eleven_pair
  have nx := norm_ne_one_of_disk hx
  have away {t : O} {r : ZMod 49} (ht : residue49 t=r) (hn : (ZMod.cast r : ZMod 7)≠0) :
      (x:K)≠(t:K) := fun eq => nx (eq ▸ norm_one_of_residue ht hn)
  have noRoot {A : Chart} {r a s b : ZMod 49} (L : LocalPair A r a s b) (V : Valid A)
      (rs : r≠s) (rn : (ZMod.cast r : ZMod 7)≠0) (sn : (ZMod.cast s : ZMod 7)≠0) :
      (A.u.map (Rat.castHom K)).eval (x:K)≠0 := by
    rw [localPair_factorization L V rs]
    simpa only [eval_mul,eval_sub,eval_X,eval_C] using
      mul_ne_zero (sub_ne_zero.mpr (away L.xOrd_residue rn)) (sub_ne_zero.mpr (away L.xBranch_residue sn))
  intro A hA root
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact (noRoot Q eleven_valid (by decide) (by decide) (by decide) root).elim
  · exact (noRoot P seed_valid (by decide) (by decide) (by decide) root).elim
  · simp [pointChart]
  · have x0 : (x:K)=0 := by simpa only [branch,Polynomial.map_X,eval_X] using root
    exact (xn (by exact_mod_cast x0)).elim

/-- At the noncentral rational point the opposite sheet contributes zero, so
the signed sheet already gives the full trace residue on the line. -/
theorem moving_sheet_trace {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (z : Bool)
    (hx : inDisk z x) (xn : x≠0) (m n : ℤ) (f : Fˣ)
    (rel : anchor^n*toPrincipalIdeal Affine F f=(diskDivisor h z)^m)
    (B : K⟦X⟧) (yB : B.constantCoeff=(y:K))
    (eq : (ps B)^2=finite (x:K) (pRat (modelPolynomial K)))
    (c : Kˣ) (N : ℕ) (D : K[X]) :
    let R := logApprox (f:F) c N
    residue (sheet (finite (x:K) R.re) (finite (x:K) R.im) (finite (x:K) (pRat D)) (ps B)) =
      resFinite (x:K) (R.im*pRat D) := by
  intro R
  have yn := tested_ordinate_nonzero h xn
  have Bn : ps B≠0 := by
    intro E
    apply yn
    rw [←yB,←ps_coeff_zero,E,HahnSeries.coeff_zero]
  have negEq : (ps (-B))^2=finite (x:K) (pRat (modelPolynomial K)) := by
    simpa only [map_neg,neg_sq] using eq
  have opp := logApprox_opposite_sheet_residue_zero h z m n f rel (x:K) (-B) negEq yn
    (by rw [map_neg,yB]) (moving_fibre_ordinates hx xn) c N D
  dsimp only at opp
  rw [show ps (-B) = -ps B from (HahnSeries.ofPowerSeries ℤ K).map_neg _] at opp
  have T := unramified_finite_trace (x:K) R.re R.im (pRat D) Bn
  exact (add_zero _).symm.trans ((congrArg (_ + ·) opp.symm).trans T)

#print axioms moving_fibre_ordinates
#print axioms moving_sheet_trace
end
end MagicSquareCenter.MixedAbelFibreSum
