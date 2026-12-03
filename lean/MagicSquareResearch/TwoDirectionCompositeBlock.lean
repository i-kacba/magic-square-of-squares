import MagicSquareResearch.EFERungeCompositeComponent
import MagicSquareResearch.TwoPrimeIntermediateWords

/-! The two-block input supplied by grouping actual Gaussian word factors. -/
namespace TwoDirectionComposite

open ThreePrimeResidual

structure Block where
  generator : G
  word : Fin 4 → G
  omitted : Fin 4
  primitive : EFEComposite.Primitive generator
  odd : Odd (normZ generator)
  large : 1 < normZ generator
  norm_word : ∀ j, normZ (word j)=(normZ generator)^2
  extreme : ∀ j≠omitted, word j=generator^2 ∨ word j=star (generator^2)
  exceptional_dvd : ∀ p : ℕ, p.Prime → p∣(normZ generator).natAbs → (p:G)∣word omitted

def Block.size (P : Block) : ℤ := normZ P.generator

def Block.extremeSquare (P : Block) : G := (P.generator^2)^2

theorem Block.size_pos (P : Block) : 0<P.size :=
  (show (0:ℤ)<1 by decide).trans P.large

theorem Block.extreme_norm (P : Block) : normZ P.extremeSquare=P.size^4 := by
  simp only [Block.extremeSquare,Block.size,normZ_pow,←pow_mul]

theorem Block.extreme_primitive (P : Block) : EFEComposite.Primitive P.extremeSquare := by
  simpa only [Block.extremeSquare,←pow_mul] using EFEComposite.primitive_pow P.primitive P.odd 4

theorem Block.extreme_component (P : Block) :
    ∃ p : ℕ, p.Prime ∧ p%4=1 ∧ p∣(normZ P.generator).natAbs ∧
      ∃ f : G →+* ZMod (p^2), f P.extremeSquare=0 ∧ IsUnit (f (star P.extremeSquare)) := by
  obtain ⟨p,hp,p4,pd,⟨C⟩⟩ := EFERunge.exists_split_component P.primitive P.odd P.large
  refine ⟨p,hp,p4,pd,C.f,?_,?_⟩
  · rw [Block.extremeSquare,map_pow,map_pow,C.kill,zero_pow (by decide : (2:ℕ)≠0)]
  · simpa only [Block.extremeSquare,star_pow,map_pow] using (C.other.pow 2).pow 2

theorem rational_square_zero {p : ℕ} (f : G →+* ZMod (p^2)) {z : G} (h : (p:G)^2∣z) :
    f z=0 := by
  obtain ⟨v,hv⟩ := h
  have E : f ((p:G)^2)=0 := by rw [map_pow,map_natCast,←Nat.cast_pow,ZMod.natCast_self]
  rw [hv,map_mul,E,zero_mul]

private theorem norm_neg (z : G) : normZ (-z)=normZ z := by
  simp [normZ,Zsqrtd.re_neg,Zsqrtd.im_neg]

/-- Orient a regular word in the first block and retain the rational
divisors of the squared residual word from the second block. -/
theorem align (P Q : Block) (j : Fin 4) (regular : j≠P.omitted) {d : ℤ}
    (fit : |offset (P.word j*Q.word j)|=|d|) :
    ∃ C : G, normZ C=Q.size^4 ∧ (P.extremeSquare*C).im=d ∧
      ∀ {s : ℕ}, (s:G)∣Q.word j → (s:G)^2∣C := by
  let w := Q.word j
  have wN : normZ (w^2)=Q.size^4 := by
    rw [normZ_pow,Q.norm_word j,Block.size,←pow_mul]
  have H : ∃ C : G, normZ C=Q.size^4 ∧ |(P.extremeSquare*C).im|=|d| ∧
      ∀ {s : ℕ}, (s:G)∣w → (s:G)^2∣C := by
    rcases P.extreme j regular with L|R
    · refine ⟨w^2,wN,?_,fun D => pow_dvd_pow_of_dvd D 2⟩
      simpa only [offset,L,mul_pow,Block.extremeSquare] using fit
    · refine ⟨star (w^2),(normZ_star _).trans wN,?_,fun D =>
        TwoPrimeCenter.Intermediate.star_rational_dvd (pow_dvd_pow_of_dvd D 2)⟩
      have E : P.extremeSquare*star (w^2)=star ((P.word j*w)^2) := by
        rw [R,mul_pow,star_mul]
        simp only [Block.extremeSquare,star_pow,star_star]
        exact mul_comm _ _
      simpa only [E,Zsqrtd.im_star,abs_neg,offset] using fit
  obtain ⟨C,N,M,D⟩ := H
  rcases abs_eq_abs.mp M with M|M
  · exact ⟨C,N,M,D⟩
  · exact ⟨-C,(norm_neg C).trans N,by simp only [mul_neg,Zsqrtd.im_neg,M,neg_neg],
      fun h => dvd_neg.mpr (D h)⟩

#print axioms Block.extreme_component
#print axioms align
end TwoDirectionComposite
