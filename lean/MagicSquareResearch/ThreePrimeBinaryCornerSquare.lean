import MagicSquareResearch.ThreePrimeBinaryEdgeSquare
import MagicSquareResearch.ThreePrimeBinaryCornerAlignment
import MagicSquareResearch.ThreePrimeBinaryCornerResidues
import MagicSquareResearch.ThreePrimeBinaryCornerSystem

/-! The 111/111 form on a physical square and the two corrected forms left over. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

theorem two_full_corner_excluded {A : Fin 3 → G} (B : Blocks A) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord 14 A) x y) : False := by
  obtain ⟨x',y',μ,h,q₁,q₂,μ0,h0,_,_,bound⟩ := two_quotients (n:=14) (by decide) (by decide) B distinct fit
  have nz := (MagicNumbers.magnitudes_of_fits distinct fit).1
  obtain ⟨a,b,c,d,sa,sb,sc,sd,E,F⟩ := corner_alignment q₁ q₂ B nz
  have E' := E
  simp only [←Int.cast_neg] at E'
  obtain ⟨M,H⟩ := corner_residues B (μ:= -μ) sa sb sc sd ⟨neg_ne_zero.mpr μ0,h0⟩
    (by simpa only [neg_mul,abs_neg,if_pos rfl,if_true] using bound) E' F
  rw [M] at E'; rw [H] at F
  have ax (i : Fin 3) (n : ℕ) (l : 0<n) := EFEComposite.pow_off_axes (B.primitive i) (B.odd i) (B.big i) l
  let W := (A 2)^2
  have R : (A 2)^4=W^2 := by dsimp [W]; ring
  have circ : W.re^2+W.im^2=(normZ (A 2))^2 := normZ_pow _ 2
  rw [R] at E' F
  obtain ⟨t,k,t0,K,T⟩ := corner_coordinates (P:=(A 0)^4) (Q:=(A 1)^4) (W:=W)
    (ax 2 2 (by decide)).1 (ax 2 2 (by decide)).2 circ E' F
  have non : normZ (A 0)≠normZ (A 1) := by
    intro N
    have cp := B.cop 0 1 (by decide)
    rw [←N,Nat.coprime_self] at cp
    have := B.big 0
    omega
  apply corner_system_excluded (t:=t) (a:=(a:ℚ)) (b:=(b:ℚ)) (c:=(c:ℚ)) (d:=(d:ℚ))
    (A:=(((A 0)^4).re:ℚ)) (B:=(((A 0)^4).im:ℚ)) (X:=(((A 1)^4).re:ℚ)) (Y:=(((A 1)^4).im:ℚ)) (p:=((normZ (A 0):ℤ):ℚ)) (q:=((normZ (A 1):ℤ):ℚ)) (k:=k)
    (by exact_mod_cast (show 0<normZ (A 0) by have := B.big 0; omega))
    (by exact_mod_cast (show 0<normZ (A 1) by have := B.big 1; omega))
    (by exact_mod_cast non) (by exact_mod_cast (ax 0 4 (by decide)).2)
    (by exact_mod_cast (show ((A 0)^4).re^2+((A 0)^4).im^2=(normZ (A 0))^4 from normZ_pow _ 4))
    (by exact_mod_cast (show ((A 1)^4).re^2+((A 1)^4).im^2=(normZ (A 1))^4 from normZ_pow _ 4))
    t0 K (by exact_mod_cast sa) (by exact_mod_cast sb) (by exact_mod_cast sc) (by exact_mod_cast sd) T

/-- Only the corrected 0101 forms can represent the binary branch. Each
witness keeps its original norm-p generator before it is squared. -/
theorem square_binary_iff_corrected {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    BalancedExtremeRealization p q r x y ↔ AssignedClass 15 p q r x y ∨ AssignedClass 17 p q r x y := by
  let x := g 0 0-g 1 1; let y := g 0 2-g 1 1
  have norm : g=grid ((e:ℤ)^2) x y := by
    calc g=grid (g 1 1) x y := ((lines_iff g s).mp lines).2
         _=grid ((e:ℤ)^2) x y := by rw [center]
  constructor
  · intro bin
    obtain ⟨n,S⟩ := grid_binary_assigned he hp hq hr pq pr qr (norm ▸ prim) (norm ▸ distinct) (norm ▸ sq) bin
    obtain ⟨A,_,B,_,fit⟩ := S.realizes
    have kept := class_in_four B (norm ▸ distinct) fit
    have cases' : ∀ n : Fin 28, n∈remaining → n=14 ∨ n=15 ∨ n=16 ∨ n=17 := by decide
    rcases cases' n kept with rfl|rfl|rfl|rfl
    · exact (two_full_corner_excluded B (norm ▸ distinct) fit).elim
    · exact Or.inl S
    · exact (two_full_edge_excluded B (norm ▸ distinct) fit).elim
    · exact Or.inr S
  · exact fun H => H.elim AssignedClass.original AssignedClass.original

theorem square_named_of_corrected_exclusions {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (no_corner_0101 : ¬AssignedClass 15 p q r (g 0 0-g 1 1) (g 0 2-g 1 1))
    (no_edge_0101 : ¬AssignedClass 17 p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    Nonempty (CertifiedSquare p q r (g 0 0-g 1 1) (g 0 2-g 1 1)) := by
  apply primitive_square_named lines prim distinct sq center he hp hq hr pq pr qr
  intro bin
  exact ((square_binary_iff_corrected lines prim distinct sq center he hp hq hr pq pr qr).mp bin).elim
    no_corner_0101 no_edge_0101

#print axioms two_full_corner_excluded
#print axioms square_binary_iff_corrected
#print axioms square_named_of_corrected_exclusions
end ThreePrimeResidual.Physical.Binary
