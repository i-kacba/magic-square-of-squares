import MagicSquareResearch.ThreePrimePhysicalNamed
import MagicSquareResearch.ThreePrimePhysicalValuation

/-! A direct statement for an actual nine-cell magic square and its physical class. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter

/-- The selected class has the original raw marker and its named Gaussian
representative realizes the same two corner pairs and the same two edge pairs. -/
structure CertifiedSquare (p q r : ℕ) (x y : ℤ) where
  I : Intermediate p q r x y
  name : String
  a : G
  b : G
  c : G
  listed : (Audit.rawKey I.m (code I.M.Q) (code I.M.R),name) ∈ Audit.catalogue
  ha : normZ a=p
  lowerNorms : SamePair (normZ b) (normZ c) q r
  physical : Fits (Audit.namedWord name a b c) x y
  marker : ∀ j, Middle p (directions x y j) ↔ j=I.m

/-- This is the signed physical argument of the existing ledger reduction. -/
theorem CertifiedSquare.signed {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y) :
    let d := fun j => offset (Audit.namedWord S.name S.a S.b S.c j)
    Layout (d 0) (d 1) (d 2) (d 3) :=
  Audit.layout_of_same_pairs S.physical.1 S.physical.2

/-- The binary branch is equivalent to an integer condition on the four
offsets. The complementary branch identifies an actual named realization. -/
theorem grid_named_iff {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) :
    (BalancedExtremeRealization p q r x y ↔ ∀ j, ¬Middle p (directions x y j)) ∧
    (Nonempty (CertifiedSquare p q r x y) ↔ ∃ j, Middle p (directions x y j)) := by
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have split := primitive_center_prime_mod_four hp pe prim sq
  have odd : p%2=1 := by omega
  have bin : BalancedExtremeRealization p q r x y → ∀ j, ¬Middle p (directions x y j) := by
    rintro ⟨a,b,c,M,ha,hb,hc,hm,H⟩ j K
    exact H j ((marker_iff_middle hp hq hr pq pr odd ha hb hc hm j).mpr K)
  have mark (I : Intermediate p q r x y) (j : Fin 4) : Middle p (directions x y j) ↔ j=I.m := by
    rw [←marker_iff_middle hp hq hr pq pr odd I.ha I.hb I.hc I.aligned j,I.firstRow]
    by_cases h : j=I.m <;> simp [h]
  have alt := grid_alternative he hp hq hr pq pr qr prim distinct sq
  constructor
  · refine ⟨bin,fun no => ?_⟩
    exact alt.elim id (fun witness => witness.elim (fun I => (no I.m ((mark I I.m).mpr rfl)).elim))
  · constructor
    · rintro ⟨S⟩; exact ⟨S.I.m,(S.marker _).mpr rfl⟩
    · rintro ⟨j,h⟩
      obtain ⟨I⟩ := alt.resolve_left (fun H => bin H j h)
      obtain ⟨name,a,b,c,mem,ha,ns,hf⟩ := intermediate_named I
      exact ⟨⟨I,name,a,b,c,mem,ha,ns,hf,mark I⟩⟩

/-- Exact alternatives on the original integer array, using its physical corner entries. -/
theorem primitive_square_iff {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    : let x := g 0 0-g 1 1
      let y := g 0 2-g 1 1
      (BalancedExtremeRealization p q r x y ↔ ∀ j, ¬Middle p (directions x y j)) ∧
      (Nonempty (CertifiedSquare p q r x y) ↔ ∃ j, Middle p (directions x y j)) := by
  let x := g 0 0-g 1 1
  let y := g 0 2-g 1 1
  have norm : g=grid ((e:ℤ)^2) x y := by
    calc g=grid (g 1 1) x y := ((lines_iff g s).mp lines).2
         _=grid ((e:ℤ)^2) x y := by rw [center]
  exact grid_named_iff he hp hq hr pq pr qr (norm ▸ prim) (norm ▸ distinct) (norm ▸ sq)

/-- Arbitrary physical layout, with all eight magic lines and nine distinct
positive square entries. The only hypothesis needed beyond the physical
givens for a named class is the corrected balanced/extreme exclusion. -/
theorem primitive_square_named {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (no_balanced_extreme : ¬BalancedExtremeRealization p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    Nonempty (CertifiedSquare p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) := by
  have h := primitive_square_iff lines prim distinct sq center he hp hq hr pq pr qr
  apply h.2.mpr
  by_contra! no
  exact no_balanced_extreme (h.1.mpr no)

#print axioms grid_named_iff
#print axioms primitive_square_iff
#print axioms primitive_square_named
end ThreePrimeResidual.Physical
