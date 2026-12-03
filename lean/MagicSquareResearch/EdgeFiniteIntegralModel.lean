import MagicSquareResearch.EdgePoleFivePrimes

/-! A homogeneous integral model for the individual square tests at edge 24/25. -/
namespace MagicSquares.Witness.EdgeSieve.FinitePole

open SmoothEdge

structure Coordinates where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ

namespace Coordinates

def equations (s : Coordinates) := 77*s.A^4+3*s.D^4=5*s.B^4 ∧ 17*s.A^4+63*s.D^4=5*s.C^4
def K (s : Coordinates) : ℤ := s.D*s.A*s.B*s.C
def H (s : Coordinates) : ℤ := 10*s.K^2
def N (s : Coordinates) : ℤ := 1309*s.A^8-189*s.D^8
def M (s : Coordinates) : ℤ := 1309*s.A^8+102*s.A^4*s.D^4+189*s.D^8
def L (s : Coordinates) : ℤ := 1309*s.A^8+9702*s.A^4*s.D^4+189*s.D^8

def coord (s : Coordinates) (n : ℤ) := (n:ℚ)/(s.H:ℚ)

theorem sums_differences {s : Coordinates} (eq : s.equations) :
    s.M-s.N=30*s.D^4*s.C^4 ∧ s.M+s.N=170*s.A^4*s.B^4 ∧
    s.L-s.N=630*s.D^4*s.B^4 ∧ s.L+s.N=770*s.A^4*s.C^4 := by
  obtain ⟨hb,hc⟩ := eq
  unfold M N L
  exact ⟨by linear_combination 6*s.D^4*hc,by linear_combination 34*s.A^4*hb,
    by linear_combination 126*s.D^4*hb,by linear_combination 154*s.A^4*hc⟩

theorem differences {s : Coordinates} (eq : s.equations) (kn : s.K≠0) :
    (s.coord s.M)^2=(s.coord s.N)^2+51 ∧ (s.coord s.L)^2=(s.coord s.N)^2+4851 := by
  obtain ⟨e1,e2,e3,e4⟩ := sums_differences eq
  have B : s.M^2-s.N^2=51*s.H^2 := by
    rw [sq_sub_sq,e1,e2]
    unfold H K
    ring
  have C : s.L^2-s.N^2=4851*s.H^2 := by
    rw [sq_sub_sq,e3,e4]
    unfold H K
    ring
  have hn : (s.H:ℚ)≠0 := by
    exact_mod_cast (show s.H≠0 from mul_ne_zero (by decide) (pow_ne_zero _ kn))
  unfold coord
  constructor
  · have E := congrArg (fun z : ℤ => (z:ℚ)) B
    push_cast at E
    field_simp [hn]
    linear_combination E
  · have E := congrArg (fun z : ℤ => (z:ℚ)) C
    push_cast at E
    field_simp [hn]
    linear_combination E

def tests (s : Coordinates) := IsSquare (1250*s.K^2+5*s.N) ∧ IsSquare (1250*s.K^2-5*s.N) ∧
    IsSquare (2600*s.K^2+10*s.M) ∧ IsSquare (7400*s.K^2+10*s.L)

def rationalTests (s : Coordinates) := IsSquare (50+2*s.coord s.N) ∧ IsSquare (50-2*s.coord s.N) ∧
    IsSquare (26+s.coord s.M) ∧ IsSquare (74+s.coord s.L)

private theorem scaled {z : ℤ} {k x : ℚ} (kn : k≠0) (e : (z:ℚ)=k^2*x) :
    IsSquare z ↔ IsSquare x := by
  rw [←Rat.isSquare_intCast_iff,e]
  constructor
  · intro sq
    have H := sq.div (IsSquare.sq k)
    rwa [mul_div_cancel_left₀ x (pow_ne_zero 2 kn)] at H
  · exact (IsSquare.sq k).mul

theorem integral_tests_iff {s : Coordinates} (kn : s.K≠0) : s.tests ↔ s.rationalTests := by
  have k : (s.K:ℚ)≠0 := by exact_mod_cast kn
  have k5 : 5*(s.K:ℚ)≠0 := mul_ne_zero (by norm_num) k
  have k10 : 10*(s.K:ℚ)≠0 := mul_ne_zero (by norm_num) k
  unfold tests rationalTests
  apply and_congr
  · apply scaled k5
    unfold coord H
    push_cast
    field_simp [k] <;> ring
  apply and_congr
  · apply scaled k5
    unfold coord H
    push_cast
    field_simp [k] <;> ring
  apply and_congr
  · apply scaled k10
    unfold coord H
    push_cast
    field_simp [k] <;> ring
  · apply scaled k10
    unfold coord H
    push_cast
    field_simp [k] <;> ring

def range (s : Coordinates) := 0<(s.coord s.N)^2 ∧ (s.coord s.N)^2<625 ∧ (s.coord s.N)^2≠49

private theorem signed_sq {k a u : ℚ} (kp : 0<k) (prod : (k+a)*(k-a)=u^2) :
    IsSquare (k+|a|) ↔ IsSquare (k+a) ∧ IsSquare (k-a) := by
  have recover {x y : ℚ} (pos : 0<x) (h : x*y=u^2) (sq : IsSquare x) : IsSquare y := by
    have S := (IsSquare.sq u).div sq
    rwa [←h,mul_div_cancel_left₀ _ pos.ne'] at S
  rcases le_or_gt 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    exact ⟨fun sq => ⟨sq,recover (by linarith) prod sq⟩,And.left⟩
  · rw [abs_of_neg ha,←sub_eq_add_neg]
    exact ⟨fun sq => ⟨recover (by linarith) ((mul_comm ..).trans prod) sq,sq⟩,And.right⟩

private theorem plus_iff_abs {k a u : ℚ} (kp : 0<k) (pos : 0<k+a)
    (prod : (k+a)*(k-a)=u^2) : IsSquare (k+a) ↔ IsSquare (k+|a|) := by
  rw [signed_sq kp prod]
  refine ⟨fun sq => ⟨sq,?_⟩,And.left⟩
  have H := (IsSquare.sq u).div sq
  rwa [←prod,mul_div_cancel_left₀ _ pos.ne'] at H

/-- The first two signed tests construct v. One test for each of the
other two coordinates then suffices for all six individual squares. -/
theorem tests_iff_lift {s : Coordinates} (eq : s.equations) (kn : s.K≠0) (ran : s.range) :
    s.tests ↔ ∃ v : ℚ, -25<v ∧ v<25 ∧ v^2≠576 ∧
      (s.coord s.N)^2=625-v^2 ∧ SixSquares v := by
  let a := s.coord s.N
  let b := s.coord s.M
  let c := s.coord s.L
  obtain ⟨ap,small,nc⟩ := ran
  change 0<a^2 at ap
  change a^2<625 at small
  change a^2≠49 at nc
  obtain ⟨b2,c2⟩ := differences eq kn
  change b^2=a^2+51 at b2
  change c^2=a^2+4851 at c2
  have bp : 0<26+b := by nlinarith
  have cp : 0<74+c := by nlinarith
  have impl (v : ℚ) (lo : -25<v) (hi : v<25) (ev : a^2=625-v^2) :
      s.rationalTests ↔ SixSquares v := by
    have pair : Paired v |a| |b| |c| := ⟨by rwa [sq_abs],by rw [sq_abs,b2,ev]; ring,
      by rw [sq_abs,c2,ev]; ring⟩
    rw [six_iff_paired_tests lo hi (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) pair]
    unfold rationalTests
    change (IsSquare (50+2*a) ∧ IsSquare (50-2*a) ∧ IsSquare (26+b) ∧ IsSquare (74+c)) ↔ _
    rw [show 2*|a|=|2*a| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)]]
    rw [signed_sq (u:=2*v) (by norm_num) (by linear_combination -4*ev),
      ←plus_iff_abs (u:=v) (by norm_num) bp (by linear_combination -b2-ev),
      ←plus_iff_abs (u:=v) (by norm_num) cp (by linear_combination -c2-ev)]
    tauto
  rw [integral_tests_iff kn]
  constructor
  · intro T
    obtain ⟨i,ei⟩ := T.1.exists_sq
    obtain ⟨j,ej⟩ := T.2.1.exists_sq
    change 50+2*a=i^2 at ei
    change 50-2*a=j^2 at ej
    let v := i*j/2
    have ev : a^2=625-v^2 := by
      have prod := congrArg₂ (·*·) ei ej
      dsimp [v]
      linear_combination -prod/4
    have lo : -25<v := by nlinarith
    have hi : v<25 := by nlinarith
    exact ⟨v,lo,hi,fun e => nc (by linarith),ev,(impl v lo hi ev).mp T⟩
  · rintro ⟨v,lo,hi,_,ev,six⟩
    exact (impl v lo hi ev).mpr six

end Coordinates
#print axioms Coordinates.sums_differences
#print axioms Coordinates.integral_tests_iff
#print axioms Coordinates.tests_iff_lift
end MagicSquares.Witness.EdgeSieve.FinitePole
