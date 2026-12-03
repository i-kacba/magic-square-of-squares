import MagicSquareResearch.MixedDyadicDivisorsFactors
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! The two exact factors are irreducible over Q₂. The four rational components are squares. -/
namespace MagicSquareCenter.MixedDyadicDivisors
open Polynomial
noncomputable section

private abbrev incl : O →+* Q := PadicInt.Coe.ringHom
private abbrev mod8 : O →+* ZMod 8 := PadicInt.toZModPow 3

private theorem residue_square {w : O} {r : Q} (H : r^2=incl w) : IsSquare (mod8 w) := by
  have hn : ‖r‖^2≤1 := by rw [←norm_pow,H]; exact PadicInt.norm_le_one w
  have B : ‖r‖≤1 := (sq_le_sq₀ (norm_nonneg r) zero_le_one).mp (by simpa using hn)
  let t : O := ⟨r,B⟩
  have eq : w=t*t := by
    apply Subtype.ext
    exact H.symm.trans (pow_two r)
  exact ⟨mod8 t,by rw [eq,map_mul]⟩

private theorem irreducible_disc {a b k w : O} (nk : incl k≠0)
    (D : a^2-4*b=k^2*w) (obstruction : ¬IsSquare (mod8 w)) :
    Irreducible (quad (incl a) (incl b)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_eq_of_degree_eq_some (quad_monic_degree _ _).2]
    decide
  · intro x H
    have root : x^2+incl a*x+incl b=0 := by simpa [IsRoot,quad,add_assoc] using H
    have ED : incl a^2-4*incl b=incl k^2*incl w := by
      simpa only [map_sub,map_mul,map_ofNat,map_pow] using congrArg incl D
    apply obstruction
    apply residue_square (r:=(2*x+incl a)/incl k)
    field_simp [nk]
    linear_combination 4*root + ED

private theorem mod8_form (c : ℕ) (z : O) : mod8 ((c:O)+8*z)=(c:ZMod 8) := by
  have H : mod8 8=0 := by rw [map_ofNat]; decide
  simp only [map_add,map_natCast,map_mul,H,zero_mul,add_zero]

theorem Factors.irreducible_F (f : Factors) : Irreducible f.F := by
  obtain ⟨m,A⟩ := f.nearA
  obtain ⟨n,B⟩ := f.nearB
  let z : O := 72851547+49444352*m+8388608*m^2-8192*n
  apply irreducible_disc (k:=8) (w:=6+8*z) (by rw [map_ofNat]; norm_num)
  · rw [A,B]; dsimp [z]; ring
  · have e : mod8 (6+8*z)=6 := mod8_form 6 z
    rw [e]; decide +kernel

theorem Factors.irreducible_G (f : Factors) : Irreducible f.G := by
  obtain ⟨m,A⟩ := f.nearC
  obtain ⟨n,B⟩ := f.nearD
  let z : O := 89323346+13686688*m+524288*m^2-512*n
  apply irreducible_disc (k:=32) (w:=7+8*z) (by rw [map_ofNat]; norm_num)
  · rw [A,B]; dsimp [z]; ring
  · have e : mod8 (7+8*z)=7 := mod8_form 7 z
    rw [e]; decide +kernel

/-- The non-Weierstrass pair also forms a single closed point of degree two. -/
theorem irreducible_u : Irreducible u := by
  have E : u=quad (incl (-30)) (incl (-23)) := by simp [u,map_neg,map_ofNat]
  rw [E]
  apply irreducible_disc (k:=4) (w:=6+8*7) (by rw [map_ofNat]; norm_num)
  · norm_num
  · have eq : mod8 (6+8*7)=6 := mod8_form 6 7
    rw [eq]; decide +kernel

private theorem near_square (z : O) : IsSquare (incl (1+8*z)) := by
  obtain ⟨w,W⟩ := square_one_eight z
  exact (show IsSquare (1+8*z) from ⟨w,by simpa only [pow_two] using W.symm⟩).map incl

theorem Factors.rational_values_square (f : Factors) :
    IsSquare (1:Q) ∧ IsSquare (-124:Q) ∧ IsSquare (eval 0 f.F) ∧ IsSquare (-23:Q) := by
  obtain ⟨q,H⟩ := f.nearB
  obtain ⟨z,Z⟩ := square_one_eight (-4)
  have A : (incl z)^2= -31 := by
    have M := congrArg incl Z
    simp only [map_pow,map_one,map_ofNat,map_add,map_mul,map_neg] at M
    linear_combination M
  refine ⟨⟨1,by simp⟩,⟨2*incl z,by linear_combination -4*A⟩,?_,?_⟩
  · have eq : f.b=1+8*(119991+131072*q) := by rw [H]; ring
    simpa [Factors.F,quad,eq,incl] using near_square (119991+131072*q)
  · have eq : incl (1+8*(-3))= -23 := by
      simp only [map_add,map_one,map_mul,map_ofNat,map_neg]; norm_num
    rw [←eq]; exact near_square (-3)

#print axioms irreducible_u
#print axioms Factors.irreducible_F
#print axioms Factors.irreducible_G
#print axioms Factors.rational_values_square
end
end MagicSquareCenter.MixedDyadicDivisors
