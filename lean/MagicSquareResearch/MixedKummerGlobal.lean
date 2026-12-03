import MagicSquareResearch.MixedKummerNorm
import MagicSquareResearch.MixedQuarticParity

/-! The global squareclasses of an actual reduced Mumford pair. -/
namespace MagicSquareCenter.MixedKummerNorm
open Polynomial MixedQuarticOrder MixedKummerReal
noncomputable section

private theorem beta_ne {u : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2) : mumfordValue u≠0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (poly_monic ℚ) M.ne_zero (by rw [poly_natDegree]; omega)

private theorem generators {u v : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2)
    (divides : u∣curve ℚ-v^2) :
    ∃ (a b c d : Fin 2) (z : K), mumfordValue u =
      (-1:K)^a.val*theta^b.val*(eta:K)^c.val*((piOne:K)*(piTwo:K))^d.val*z^2 :=
  global_masks_of_good_places (beta_ne M deg)
    (fun p good => MixedKummerRelative.mumford_beta p good M divides)
    (mumford_abs_norm_square M divides)

abbrev dyadicGenerator : K := (piOne:K)*(piTwo:K)

private def pack (a b c d : Fin 2) : BitVec 4 :=
  BitVec.ofNat 4 (a.val+2*b.val+4*c.val+8*d.val)

private theorem pack_eq (a b c d : Fin 2) :
    maskRepresentative dyadicGenerator (pack a b c d)=
      (-1:K)^a.val*theta^b.val*(eta:K)^c.val*dyadicGenerator^d.val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [maskRepresentative,pack,BitVec.getLsbD] <;> simp (config := {decide := true})

/-- Every reduced pair supplies a named mask and the real-sign condition
on that very mask. Degree zero includes the identity chart. -/
theorem mumford_global_mask {u v : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2)
    (divides : u∣curve ℚ-v^2) :
    ∃ (m : BitVec 4) (q : K), q≠0 ∧
      maskRepresentative dyadicGenerator m=mumfordValue u*q^2 ∧
      (m.getLsbD 3=false → m.getLsbD 0=m.getLsbD 1) := by
  obtain ⟨a,b,c,d,z,Z⟩ := generators M deg divides
  have n : z≠0 := by
    intro e
    exact beta_ne M deg (by simpa only [e,zero_pow (by decide : 2≠0),mul_zero] using Z)
  have E : maskRepresentative dyadicGenerator (pack a b c d)=mumfordValue u*(z⁻¹)^2 := by
    rw [pack_eq,Z,inv_pow,mul_assoc _ (z^2) _,mul_inv_cancel₀ (pow_ne_zero 2 n),mul_one]
  exact ⟨pack a b c d,z⁻¹,inv_ne_zero n,E,fun h => realSign_of_squareclass h M deg divides (inv_ne_zero n) E⟩

/-- All four generators have positive square norm. This removes the
possible negative rational squareclass left by finite valuations. -/
theorem mumford_alpha_square {u v : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2)
    (divides : u∣curve ℚ-v^2) : IsSquare (alpha u) := by
  obtain ⟨a,b,c,d,z,Z⟩ := generators M deg divides
  have norm (s : O) : Algebra.norm ℚ (s:K)=(Algebra.norm ℤ s:ℚ) := (Algebra.coe_norm_int s).symm
  have sign : Algebra.norm ℚ (-1:K)=1 := by
    rw [show (-1:K)=algebraMap ℚ K (-1) by simp,Algebra.norm_algebraMap,MixedQuarticOrder.degree]
    norm_num
  have N : IsSquare (Algebra.norm ℚ (mumfordValue u)) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨(2:ℚ)^d.val*Algebra.norm ℚ z,?_⟩
    rw [Z,show theta=(thetaInt:K) from rfl]
    simp only [map_mul,map_pow,sign,norm,norm_theta,norm_eta,norms_dyadic.1,norms_dyadic.2,
      Int.cast_one,Int.cast_neg,Int.cast_ofNat,one_pow,one_mul]
    fin_cases d
    · norm_num
    · norm_num <;> ring
  have nz : Algebra.norm ℚ (mumfordValue u)≠0 := Algebra.norm_ne_zero_iff.mpr (beta_ne M deg)
  simpa [nz] using (mumford_norm_relation M divides).2.2.div N

#print axioms mumford_global_mask
#print axioms mumford_alpha_square
end
end MagicSquareCenter.MixedKummerNorm
