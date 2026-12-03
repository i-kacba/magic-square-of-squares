import MagicSquareResearch.Secant35Dyadic

/-! Local squareclasses for the two curves of the 2-isogeny. -/
namespace MagicSquareCenter.HeavyEdgeIsogeny
open MagicSquareDescent195

def OnOriginal (x y : ℚ) : Prop := y^2=x^3-17*x^2+64*x
def OnDual (x y : ℚ) : Prop := y^2=x*(x+1)*(x+33)

private theorem coprime_not_both_dvd {p r s : ℤ} (hp : 1<p) (cp : IsCoprime r s)
    (a : p∣r) (b : p∣s) : False := by
  have H : p∣(1:ℤ) := (cp.isRelPrime a b).dvd
  have H' := Int.le_of_dvd (by decide : (0:ℤ)<1) H
  omega

private theorem no_original_two : ¬Quartic 2 (-17) 32 := by
  rintro ⟨r,s,n,C,H⟩
  have E := congrArg (fun z : ℤ => (z:ZMod 3)) H
  push_cast at E
  have table : ∀ a b c : ZMod 3, c^2=2*a^4+(-17)*a^2*b^2+32*b^4 → a=0 ∧ b=0 :=
    by decide +kernel
  obtain ⟨R,S⟩ := table r s n E
  exact coprime_not_both_dvd (by decide : (1:ℤ)<3) C
    ((ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp R)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp S)

/-- Every nonzero abscissa on the original curve is a rational square. -/
theorem original_square {x y : ℚ} (hx : x≠0) (H : OnOriginal x y) : IsSquare x := by
  have xp : 0<x := by
    by_contra! N
    have neg : x<0 := lt_of_le_of_ne N hx
    have qp : 0<x^2-17*x+64 := by nlinarith only [neg,sq_nonneg x]
    have bad : y^2<0 := by
      change y^2=x^3-17*x^2+64*x at H
      rw [H,show x^3-17*x^2+64*x=x*(x^2-17*x+64) by ring]
      exact mul_neg_of_neg_of_pos neg qp
    exact (not_lt_of_ge (sq_nonneg y)) bad
  obtain ⟨d,S,D,Q,t,T⟩ := quartic_of_point (a:= -17) (b:=64) hx (y:=y) (by
    norm_num
    unfold OnOriginal at H
    linear_combination H)
  have dp : 0<d := by
    by_contra! N
    rw [T] at xp
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast N) (sq_nonneg t))) xp
  have d2 : d∣2 := (S.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp (by simpa using D)
  have hi := Int.le_of_dvd (by decide : (0:ℤ)<2) d2
  have cases' : d=1 ∨ d=2 := by omega
  rcases cases' with rfl|rfl
  · exact (isSquare_iff_exists_sq x).mpr ⟨t,by simpa using T⟩
  · exact (no_original_two (by simpa using Q)).elim

private theorem parity_table : ∀ d r s n : ZMod 8, (d=3 ∨ d=5) →
    n^2=d*r^4+2*r^2*s^2+d*s^4 → r.val%2=s.val%2 := by
  decide +kernel

private theorem quartic_odd {d e r s n : ℤ} (C : IsCoprime r s)
    (same : (d:ZMod 8)=(e:ZMod 8)) (classes : (d:ZMod 8)=3 ∨ (d:ZMod 8)=5)
    (H : n^2=d*r^4+34*r^2*s^2+e*s^4) :
    r%2=1 ∧ s%2=1 := by
  have E := congrArg (fun z : ℤ => (z:ZMod 8)) H
  push_cast at E
  rw [←same,show (34:ZMod 8)=2 by decide +kernel] at E
  have P := parity_table d r s n classes E
  have V := ZMod.val_intCast (n:=8) r
  have W := ZMod.val_intCast (n:=8) s
  have rare : ¬(r%2=0 ∧ s%2=0) := fun h =>
    coprime_not_both_dvd (by decide : (1:ℤ)<2) C (Int.dvd_of_emod_eq_zero h.1)
      (Int.dvd_of_emod_eq_zero h.2)
  omega

private theorem plus_residue : ∀ r s : ZMod 64, r.val%2=1 → s.val%2=1 →
    3*r^4+34*r^2*s^2+11*s^4=48 := by
  decide +kernel

private theorem minus_residue : ∀ r s : ZMod 32, r.val%2=1 → s.val%2=1 →
    (-3)*r^4+34*r^2*s^2+(-11)*s^4=20 := by
  decide +kernel

private theorem no_dual_plus : ¬Quartic 3 34 11 := by
  rintro ⟨r,s,n,C,H⟩
  obtain ⟨R,S⟩ := quartic_odd C (by decide +kernel) (Or.inl rfl) H
  have X := plus_residue r s (by have := ZMod.val_intCast (n:=64) r; omega)
    (by have := ZMod.val_intCast (n:=64) s; omega)
  have E := congrArg (fun z : ℤ => (z:ZMod 64)) H
  push_cast at E
  rw [X] at E
  exact (show ∀ n : ZMod 64, n^2≠48 by decide +kernel) n E

private theorem no_dual_minus : ¬Quartic (-3) 34 (-11) := by
  rintro ⟨r,s,n,C,H⟩
  obtain ⟨R,S⟩ := quartic_odd C (by decide +kernel) (Or.inr (by decide +kernel)) H
  have X := minus_residue r s (by have := ZMod.val_intCast (n:=32) r; omega)
    (by have := ZMod.val_intCast (n:=32) s; omega)
  have E := congrArg (fun z : ℤ => (z:ZMod 32)) H
  push_cast at E
  rw [X] at E
  exact (show ∀ n : ZMod 32, n^2≠20 by decide +kernel) n E

private theorem exchange {d a e : ℤ} (H : Quartic d a e) : Quartic e a d := by
  obtain ⟨r,s,n,C,E⟩ := H
  exact ⟨s,r,n,C.symm,by linear_combination E⟩

private theorem divisors {d : ℤ} (D : d∣33) :
    d=1 ∨ d= -1 ∨ d=33 ∨ d= -33 ∨ d=3 ∨ d= -3 ∨ d=11 ∨ d= -11 := by
  have B := Nat.le_of_dvd (by decide : 0<(33:ℤ).natAbs) (Int.natAbs_dvd_natAbs.mpr D)
  change d.natAbs≤33 at B
  have lo : -33≤d := by omega
  have hi : d≤33 := by omega
  interval_cases d <;> norm_num at *

/-- The nonzero dual abscissae are in the four squareclasses of its
two-torsion translations. -/
theorem dual_squareclass {x y : ℚ} (hx : x≠0) (H : OnDual x y) :
    ∃ (d : ℤ) (t : ℚ), (d=1 ∨ d= -1 ∨ d=33 ∨ d= -33) ∧ x=(d:ℚ)*t^2 := by
  obtain ⟨d,_,D,Q,t,T⟩ := quartic_of_point (a:=34) (b:=33) hx (y:=y) (by
    norm_num
    unfold OnDual at H
    linear_combination H)
  refine ⟨d,t,?_,T⟩
  rcases divisors D with h|h|h|h|rfl|rfl|rfl|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (no_dual_plus (by simpa using Q)).elim
  · exact (no_dual_minus (by simpa using Q)).elim
  · exact (no_dual_plus (exchange (by simpa using Q : Quartic 11 34 3))).elim
  · exact (no_dual_minus (exchange (by simpa using Q : Quartic (-11) 34 (-3)))).elim

#print axioms original_square
#print axioms dual_squareclass
end MagicSquareCenter.HeavyEdgeIsogeny
