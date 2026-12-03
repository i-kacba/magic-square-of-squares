import MagicSquareResearch.Circle34225OtherCross
import MagicSquareResearch.Circle34225OtherHalving

/-! Explicit maps from a simultaneous nonbranch lift to the two upper components. -/
namespace Circle34225Other
open Circle34225 (L)
open Descent (Curve Split)
open MagicSquareCircleVariableSplit

def NoSplit : Prop := ∀ d : Bool, ∀ x : ℚ, ¬Split d x
def NoUpper : Prop := ∀ d : Bool, ∀ x y : ℚ, 0<x → Curve d x y → False

private theorem first (cert : NoSplit) {m n v r s : ℚ} (nn : n≠0) (pos : 0<L 3 19 m n)
    (V : L 8 11 m n=v^2) (R : L 19 3 m n=r^2) (S : L 3 19 m n=s^2) : False := by
  let X := 152^2*L 3 19 m n/n^2
  have P : 0<X := div_pos (mul_pos (by norm_num) pos) (sq_pos_of_ne_zero nn)
  have x0 : X=(152*s/n)^2 := by dsimp [X]; rw [S]; ring
  have x1 : X-Descent.A false=(24*r/n)^2 := by
    norm_num [Descent.A]
    dsimp [X]; rw [div_pow,mul_pow,←R]; unfold L; field_simp [nn]; ring
  have x2 : X-Descent.B false=(57*v/n)^2 := by
    norm_num [Descent.B]
    dsimp [X]; rw [div_pow,mul_pow,←V]; unfold L; field_simp [nn]; ring
  apply cert false X
  refine ⟨⟨P,?_,?_⟩,(isSquare_iff_exists_sq _).mpr ⟨_,x0⟩,
    (isSquare_iff_exists_sq _).mpr ⟨_,x1⟩,(isSquare_iff_exists_sq _).mpr ⟨_,x2⟩⟩
  · have : (Descent.A false:ℚ)<0 := by decide +kernel
    linarith
  · have : (Descent.B false:ℚ)<0 := by decide +kernel
    linarith

private theorem second (cert : NoUpper) {m n r s : ℚ} (pos : 0<L 3 19 m n)
    (P : (11*m+8*n)*(19*m-3*n)=5126*r^2) (S : L 3 19 m n=56424445*s^2) : False := by
  let H := 3*m-19*n
  have fac : H*(3*m+19*n)=L 3 19 m n := by dsimp [H,L]; ring
  have hn : H≠0 := by intro h; rw [h,zero_mul] at fac; exact pos.ne fac
  let X := 4879952*(3*m+19*n)/(185*H)
  have xp : 0<X := by
    have e : X=(4879952/185)*(L 3 19 m n/H^2) := by dsimp [X]; rw [←fac]; field_simp [hn]
    rw [e]; exact mul_pos (by norm_num) (div_pos pos (sq_pos_of_ne_zero hn))
  have xa : X-Descent.A true=2387616*(11*m+8*n)/(185*H) := by
    norm_num [Descent.A]; dsimp [X]; field_simp [hn]; dsimp [H]; ring
  have xb : X-Descent.B true=1580439*(19*m-3*n)/(185*H) := by
    norm_num [Descent.B]; dsimp [X]; field_simp [hn]; dsimp [H]; ring
  apply cert true X (169674262096416*r*s/(185*H^2)) xp
  unfold Curve; rw [xa,xb]
  have F := fac.trans S
  have e : X*(2387616*(11*m+8*n)/(185*H))*(1580439*(19*m-3*n)/(185*H))=
      (4879952*2387616*1580439/185^3)*(H*(3*m+19*n))*((11*m+8*n)*(19*m-3*n))/H^4 := by
    dsimp [X]; field_simp [hn]
  rw [e,F,P]; ring

theorem oriented (c0 : NoSplit) (c1 : NoUpper) {d : ℕ} (dd : d∈magnitudes) {m n : ℤ}
    (cp : IsCoprime m n) (nn : n≠0) (pos : 0<L 3 19 m n) (j : Joint d m n) : False := by
  have sd := (by decide +kernel : ∀ i∈magnitudes, Squarefree i) d dd
  obtain ⟨k,l,ks,ls,kd,ld,row⟩ := factors cp sd j pos
  obtain ⟨u,v,r,s,U,V,R,S⟩ := row.roots
  have pp : 0<L 3 19 (m:ℚ) n := by unfold L at *; exact_mod_cast pos
  rcases positive_classes dd ks ls kd ld cp row with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · change L 8 11 m n=1*v^2 at V
    change L 3 19 m n=1*s^2 at S
    norm_num only [one_mul,Nat.cast_one] at V R S
    apply first c0 (v:=(v:ℚ)) (r:=(r:ℚ)) (s:=(s:ℚ)) (by exact_mod_cast nn) pp
    all_goals (unfold L at *; first | exact_mod_cast V | exact_mod_cast R | exact_mod_cast S)
  · change L 3 19 m n=56424445*s^2 at S
    have S' : L 3 19 (m:ℚ) n=56424445*(s:ℚ)^2 := by unfold L at *; exact_mod_cast S
    obtain ⟨q,h|h⟩ := cross_classes cp pos row
    · apply second c1 (r:=(q:ℚ)) pp _ S'
      change (11*m+8*n)*(19*m+ -3*n)=5126*q^2 at h
      rw [show (19*(m:ℚ)-3*n)=19*m+ -3*n by ring]
      exact_mod_cast h
    · have eq : L 3 19 (m:ℚ) (-(n:ℚ))=L 3 19 (m:ℚ) n := by unfold L; ring
      apply second c1 (r:=(q:ℚ)) (eq ▸ pp) _ (eq ▸ S')
      change (11*m+ -8*n)*(19*m+3*n)=5126*q^2 at h
      convert (show (11*(m:ℚ)+ -8*n)*(19*m+3*n)=5126*(q:ℚ)^2 by exact_mod_cast h) using 1; ring

end Circle34225Other
