import MagicSquareResearch.EdgeCoupledQuarticsCover
import Mathlib.NumberTheory.Padics.Hensel

/-! The three recovered tests have the same unit square class near infinity. -/
namespace MagicSquares.Witness.EdgeSieve

open Polynomial

/-- The numerators of the signed tests in the chart z=1/R and Y=y*z^6,
after multiplying by the square of z*Y or 2*z*Y. -/
def scaledEdgeTest {A : Type*} [CommRing A] (z Y s : A) (i : Fin 3) : A :=
  ![50*z^2*Y^2 + s*Y*(1309^2-247401*z^8),
    104*z^2*Y^2 + 2*s*Y*((1309+51*z^4)^2+244800*z^8),
    296*z^2*Y^2 + 2*s*Y*((1309+4851*z^4)^2-23284800*z^8)] i

private theorem map_scaledEdgeTest {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (z Y s : A) (i : Fin 3) :
    f (scaledEdgeTest z Y s i) = scaledEdgeTest (f z) (f Y) (f s) i := by
  fin_cases i <;> simp [scaledEdgeTest,map_ofNat]

/-- Either sign of each recovered test, without using a real ordering. -/
def signedEdgeTest {F : Type*} [Field F] (t y s : F) (i : Fin 3) : F :=
  ![50+s*(t^2-247401)/y,26+s*((t+51)^2+244800)/(2*y),
    74+s*((t+4851)^2-23284800)/(2*y)] i

theorem scaled_edge_test_identity {F : Type*} [Field F] [NeZero (2:F)] {z Y : F}
    (hz : z ≠ 0) (hY : Y ≠ 0) (s : F) (i : Fin 3) :
    scaledEdgeTest z Y s i =
      ((![(1:F),2,2] i)*z*Y)^2 * signedEdgeTest (1309/z^4) (Y/z^6) s i := by
  fin_cases i <;> simp [scaledEdgeTest,signedEdgeTest] <;> field_simp [hz,hY] <;> ring

section Padic
variable {p : ℕ} [Fact p.Prime]
local notation "red" => PadicInt.toZMod (p := p)

private theorem red_zero {x : ℤ_[p]} : red x=0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]

private theorem norm_unit {x : ℤ_[p]} (h : red x ≠ 0) : ‖x‖=1 :=
  le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (fun hlt => h (red_zero.mpr hlt)))

/-- Hensel lifting for a unit root of a single monomial equation. -/
theorem edge_unit_power_lift {n : ℕ} (hn : (n:ZMod p) ≠ 0) {a u : ℤ_[p]}
    (ha : red a ≠ 0) {r : ZMod p} (hr : r ≠ 0) (h : red a*r^n=red u) :
    ∃! x : ℤ_[p], red x=r ∧ a*x^n=u := by
  let x₀ : ℤ_[p] := r.val
  have xred : red x₀=r := by simp [x₀]
  let F : Polynomial ℤ_[p] := C a*X^n-C u
  have ev (x : ℤ_[p]) : F.aeval x=a*x^n-u := by simp [F]
  have der : F.derivative.aeval x₀=a*((n:ℤ_[p])*x₀^(n-1)) := by
    simp [F,derivative_mul,derivative_pow]
  have one : ‖F.derivative.aeval x₀‖=1 := by
    apply norm_unit
    rw [der,map_mul,map_mul,map_natCast,map_pow,xred]
    exact mul_ne_zero ha (mul_ne_zero hn (pow_ne_zero _ hr))
  have small : ‖F.aeval x₀‖ < ‖F.derivative.aeval x₀‖^2 := by
    rw [one,one_pow]
    apply red_zero.mp
    rw [ev,map_sub,map_mul,map_pow,xred,h,sub_self]
  obtain ⟨x,hx,hnear,_,uniq⟩ := hensels_lemma small
  have xeq : red x=r := by
    rw [one] at hnear
    have d := red_zero.mpr hnear
    rwa [map_sub,xred,sub_eq_zero] at d
  refine ⟨x,⟨xeq,?_⟩,?_⟩
  · rwa [ev,sub_eq_zero] at hx
  · intro y hy
    apply uniq y
    · rw [ev,hy.2,sub_self]
    · rw [one]
      apply red_zero.mp
      rw [map_sub,hy.1,xred,sub_self]

theorem edge_unit_square_iff (h2 : (2:ZMod p) ≠ 0) {x : ℤ_[p]} (hx : red x ≠ 0) :
    IsSquare x ↔ IsSquare (red x) := by
  constructor
  · exact fun h => h.map red
  · intro h
    obtain ⟨r,hr⟩ := h.exists_sq
    have hr0 : r ≠ 0 := fun e => hx (by simp [hr,e])
    have e : red (1:ℤ_[p])*r^2=red x := by simp [hr]
    obtain ⟨y,hy,_⟩ := edge_unit_power_lift (n := 2) h2 (by simp) hr0 e
    exact (isSquare_iff_exists_sq _).mpr ⟨y,by simpa using hy.2.symm⟩

private theorem int_square_iff_field {x : ℤ_[p]} :
    IsSquare x ↔ IsSquare (x:ℚ_[p]) := by
  constructor
  · exact fun h => h.map PadicInt.Coe.ringHom
  · intro h
    obtain ⟨r,hr⟩ := h.exists_sq
    have hnorm : ‖r‖^2 ≤ 1 := by
      rw [← norm_pow,← hr]
      exact PadicInt.norm_le_one x
    have hbound : ‖r‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg r) zero_le_one).mp (by simpa using hnorm)
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨⟨r,hbound⟩,?_⟩
    apply Subtype.ext
    exact hr

private theorem scaled_square_class (h2 : (2:ZMod p) ≠ 0) {x : ℤ_[p]} {k y : ZMod p}
    (hk : k ≠ 0) (hy : y ≠ 0) (sq : IsSquare k) (e : red x=k*y) :
    IsSquare x ↔ IsSquare y := by
  have H : red x ≠ 0 := by rw [e]; exact mul_ne_zero hk hy
  rw [edge_unit_square_iff h2 H,e]
  exact ⟨fun h => by simpa [hk] using h.div sq, sq.mul⟩

/-- At each odd denominator prime where -1 and 2 are squares, all three
scaled tests have exactly the square class of the reduced ordinate. -/
theorem scaled_edge_test_square_iff {z Y s : ℤ_[p]} (hz : red z=0) (hy : red Y ≠ 0)
    (hs : s=1 ∨ s= -1) (h2 : (2:ZMod p) ≠ 0) (h1309 : (1309:ZMod p) ≠ 0)
    (sq2 : IsSquare (2:ZMod p)) (sqNeg : IsSquare (-1:ZMod p)) (i : Fin 3) :
    IsSquare (scaledEdgeTest z Y s i) ↔ IsSquare (red Y) := by
  have ss : IsSquare (red s) ∧ red s ≠ 0 := by
    rcases hs with e | e
    · simp [e]
    · simpa [e] using sqNeg
  let k := red s*(1309:ZMod p)^2
  have k0 : k ≠ 0 := mul_ne_zero ss.2 (pow_ne_zero _ h1309)
  have ks : IsSquare k := ss.1.mul (IsSquare.sq _)
  have eq (j : Fin 3) :
      red (scaledEdgeTest z Y s j) = (if j=0 then k else 2*k)*red Y := by
    fin_cases j <;> simp [scaledEdgeTest,hz,k,map_ofNat] <;> ring
  cases i using Fin.cases with
  | zero =>
    exact scaled_square_class h2 k0 hy ks (by simpa using eq 0)
  | succ j =>
    exact scaled_square_class h2 (mul_ne_zero h2 k0) hy (sq2.mul ks)
      (by simpa using eq j.succ)

/-- The equivalence applies to the actual signed tests in the p-adic field
at every nonzero point of the pole chart. -/
theorem signed_edge_test_square_iff {z Y s : ℤ_[p]} (hz0 : z ≠ 0)
    (hz : red z=0) (hy : red Y ≠ 0)
    (hs : s=1 ∨ s= -1) (h2 : (2:ZMod p) ≠ 0) (h1309 : (1309:ZMod p) ≠ 0)
    (sq2 : IsSquare (2:ZMod p)) (sqNeg : IsSquare (-1:ZMod p)) (i : Fin 3) :
    IsSquare (signedEdgeTest (1309/(z:ℚ_[p])^4) ((Y:ℚ_[p])/(z:ℚ_[p])^6) (s:ℚ_[p]) i)
      ↔ IsSquare (red Y) := by
  have hy0 : Y ≠ 0 := fun e => hy (by simp [e])
  have unit : (![(1:ℚ_[p]),2,2] i)*z*Y ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero ?_ (PadicInt.coe_ne_zero.mpr hz0)) (PadicInt.coe_ne_zero.mpr hy0)
    fin_cases i <;> norm_num
  have coe : ((scaledEdgeTest z Y s i : ℤ_[p]):ℚ_[p]) =
      scaledEdgeTest (z:ℚ_[p]) (Y:ℚ_[p]) (s:ℚ_[p]) i := by
    exact map_scaledEdgeTest PadicInt.Coe.ringHom z Y s i
  have eq := scaled_edge_test_identity (PadicInt.coe_ne_zero.mpr hz0)
    (PadicInt.coe_ne_zero.mpr hy0) (s:ℚ_[p]) i
  have w := (int_square_iff_field (x := scaledEdgeTest z Y s i)).symm.trans
    (scaled_edge_test_square_iff hz hy hs h2 h1309 sq2 sqNeg i)
  rw [coe,eq] at w
  refine Iff.trans ⟨fun s => (IsSquare.sq _).mul s,?_⟩ w
  intro s
  have q := s.div (IsSquare.sq ((![(1:ℚ_[p]),2,2] i)*z*Y))
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ unit)] at q

end Padic

#print axioms edge_unit_power_lift
#print axioms scaled_edge_test_square_iff
#print axioms signed_edge_test_square_iff

end MagicSquares.Witness.EdgeSieve
