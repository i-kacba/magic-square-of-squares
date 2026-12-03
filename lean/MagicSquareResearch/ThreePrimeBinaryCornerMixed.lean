import MagicSquareResearch.ThreePrimeBinaryCornerMixedAlignment
import MagicSquareResearch.ThreePrimeBinaryCornerMixedPhase
import MagicSquareResearch.ThreePrimeBinaryEdgeSquare

/-! Binary class 15 is impossible for any triple of primitive odd blocks. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

theorem corner_mixed_excluded {A : Fin 3 → G} (B : Blocks A) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord 15 A) x y) : False := by
  obtain ⟨x',y',μ,h,T,L,_,_,_,_,bound⟩ := two_quotients (n:=15) (by decide) (by decide) B distinct fit
  obtain ⟨a,b,c,d,sa,sb,sc,sd,E,F⟩ := CornerMixed.alignment B T L (MagicNumbers.magnitudes_of_fits distinct fit).1
  have axes := EFEComposite.pow_off_axes (B.primitive 1) (B.odd 1) (B.big 1) (show 0<4 by decide)
  have cop : IsCoprime ((A 2)^2) (star ((A 2)^2)) := by
    simpa [star_pow] using ((cop_conj (B.primitive 2) (B.odd 2)).pow_left (m:=2)).pow_right (n:=2)
  have n3 : normZ (A 2)≠3 := by
    intro N
    have H := congrArg (fun z : ℤ => (z:ZMod 4)) N
    have table : ∀ s t : ZMod 4, s^2+t^2≠3 := by decide
    exact table _ _ (by simpa [normZ] using H)
  have big : 12<normZ ((A 2)^2) := by
    rw [normZ_pow]
    have gt := B.big 2
    obtain ⟨t,W⟩ := B.odd 2
    have n : 4≤normZ (A 2) := by omega
    nlinarith
  exact CornerMixed.impossible (pow_ne_zero 2 (EFEComposite.nonzero_of_norm_gt (B.big 2))) cop
    (EFEComposite.primitive_pow (B.primitive 2) (B.odd 2) 2) big axes.1 axes.2
    sa sb sc sd (by simpa using bound) E F

def two_remaining : List (Fin 28) := [14,17]

theorem square_alternative_two {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    Nonempty (CertifiedSquare p q r x y) ∨ ∃ n ∈ two_remaining, RealizesClass n p q r x y := by
  rcases square_alternative_three lines prim inj sq center he hp hq hr pq pr qr with H|⟨n,M,H⟩
  · exact Or.inl H
  · have cases' : ∀ i : Fin 28, i∈three_remaining → i∈two_remaining ∨ i=15 := by decide
    rcases cases' n M with mem|rfl
    · exact Or.inr ⟨n,mem,H⟩
    · obtain ⟨A,_,B,_,fit⟩ := H
      exact (corner_mixed_excluded B (((lines_iff g s).mp lines).2 ▸ inj) fit).elim

#print axioms corner_mixed_excluded
#print axioms square_alternative_two
end ThreePrimeResidual.Physical.Binary
