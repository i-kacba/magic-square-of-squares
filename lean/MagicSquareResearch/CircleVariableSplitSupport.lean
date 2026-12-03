import MagicSquareResearch.CircleVariableSplit

/-! Prime support and projective coverage of the variable quartic twists. -/
namespace MagicSquareCircleVariableSplit
open MagicSquareCoupled

def support {R : Type*} [CommRing R] (u v : R) :=
  (u^2+v^2)*(v^2-2*u*v-u^2)*(v^2+2*u*v-u^2)

private theorem roots {F : Type*} [Field F] {u v m n : F} (h : quartic u v m n=0) :
    v*m+(-u)*n=0 ∨ v*m+u*n=0 ∨ u*m+(-v)*n=0 ∨ u*m+v*n=0 := by
  have fac : quartic u v m n = ((v*m+(-u)*n)*(v*m+u*n))*((u*m+(-v)*n)*(u*m+v*n)) := by
    unfold quartic; ring
  rw [fac] at h
  simp only [mul_eq_zero] at h
  tauto

private theorem resultant {F : Type*} [Field F] {u v m n : F}
    (prim : m≠0 ∨ n≠0) (a : quartic u v m n=0) (b : partner u v m n=0) : support u v=0 := by
  have det {s t a b : F} (e1 : s*m+t*n=0) (e2 : a*m+b*n=0) : s*b-t*a=0 := by
    rcases prim with f|f
    · exact (mul_eq_zero.mp (show (s*b-t*a)*m=0 by linear_combination b*e1-t*e2)).resolve_right f
    · exact (mul_eq_zero.mp (show (s*b-t*a)*n=0 by linear_combination s*e2-a*e1)).resolve_right f
  unfold support
  simp only [mul_eq_zero]
  rcases roots a with h|h|h|h <;> rcases roots b with k|k|k|k <;> have W := det h k <;>
    first | (left; left; linear_combination W) | (left; left; linear_combination -W)
          | (left; right; linear_combination W) | (left; right; linear_combination -W)
          | (right; linear_combination W) | (right; linear_combination -W)

theorem common_prime {u v m n : ℤ} (cop : IsCoprime m n) {p : ℕ} (hp : p.Prime)
    (a : (p:ℤ) ∣ quartic u v m n) (b : (p:ℤ) ∣ partner u v m n) :
    p ∣ (support u v).natAbs := by
  let _ : Fact p.Prime := ⟨hp⟩
  have prim : (m:ZMod p)≠0 ∨ (n:ZMod p)≠0 := by
    obtain ⟨x,y,H⟩ := cop
    have e := congrArg (fun t:ℤ => (t:ZMod p)) H
    push_cast at e
    by_contra! h
    simp [h.1,h.2] at e
  have A : quartic (u:ZMod p) v m n=0 := by
    simpa [quartic] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr a
  have B : partner (u:ZMod p) v m n=0 := by
    simpa [partner,quartic] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr b
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simpa [support] using resultant prim A B

private theorem core_divides {a b k : ℕ} (core : Squarefree a) (a0 : 0<a)
    (e : a*b=k^2) : a ∣ b := by
  obtain ⟨h,H⟩ := core.isRadical 2 k (e ▸ dvd_mul_right a b)
  refine ⟨h^2,?_⟩
  apply Nat.eq_of_mul_eq_mul_left a0
  rw [e,H]; ring

private theorem squarefree_support {a N : ℕ} (ha : Squarefree a)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ N) : a ∣ N := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hd
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simpa using h p hp (by simpa using hd)
    | succ k =>
      exact False.elim (Nat.squarefree_iff_prime_squarefree.mp ha p hp
        (by simpa [pow_two] using ((pow_dvd_pow p (by omega : 2 ≤ k+1+1)).trans hd)))


/-- The common signed square class is supported on the hypotenuse of the generating
triangle and the complementary leg of its square. -/
theorem signed_classes {u v m n : ℤ} (cop : IsCoprime m n) (an : quartic u v m n ≠ 0)
    (sq : IsSquare (quartic u v m n * partner u v m n)) :
    ∃ d : ℤ, Squarefree d ∧ d.natAbs ∣ (support u v).natAbs ∧
      IsSquare (d*quartic u v m n) ∧ IsSquare (d*partner u v m n) := by
  let A := quartic u v m n
  let B := partner u v m n
  obtain ⟨k,K⟩ := sq.exists_sq
  obtain ⟨a,h,ap,hp,H,core⟩ := Nat.sq_mul_squarefree_of_pos (n:=A.natAbs) (Int.natAbs_pos.mpr an)
  have hq : (h:ℚ)≠0 := by exact_mod_cast hp.ne'
  let d : ℤ := if 0≤A then a else -(a:ℤ)
  have absd : d.natAbs=a := by dsimp [d]; split <;> simp
  have repr : A=d*(h:ℤ)^2 := by
    have eq : ((A.natAbs:ℕ):ℤ)=(h:ℤ)^2*(a:ℤ) := by exact_mod_cast H.symm
    rw [Int.natCast_natAbs] at eq
    dsimp [d]; split
    · next pos => rw [abs_of_nonneg pos] at eq; linarith only [eq]
    · next neg => rw [abs_of_neg (lt_of_not_ge neg)] at eq; linarith only [eq]
  have qa : IsSquare (d*A) := ⟨d*h,by rw [repr]; ring⟩
  have qb : IsSquare (d*B) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(k:ℚ)/h,?_⟩
    push_cast
    field_simp [hq]
    have K' : (A:ℚ)*(B:ℚ)=(k:ℚ)^2 := by exact_mod_cast K
    have R : (A:ℚ)=(d:ℚ)*(h:ℚ)^2 := by exact_mod_cast repr
    rw [R] at K'
    linear_combination K'
  obtain ⟨s,S⟩ := qb.exists_sq
  have E : a*B.natAbs=s.natAbs^2 := by
    simpa [absd,Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs S
  have divA : a ∣ A.natAbs := H ▸ dvd_mul_left a (h^2)
  have divB := core_divides core ap E
  have divides := squarefree_support core (fun p pp pa => common_prime (u:=u) (v:=v) cop pp
    (Int.natCast_dvd.mpr (pa.trans divA)) (Int.natCast_dvd.mpr (pa.trans divB)))
  exact ⟨d,Int.squarefree_natAbs.mp (absd ▸ core),absd ▸ divides,qa,qb⟩

theorem supported_lift {k z w : ℚ} {u v : ℤ} (base : k*ht (u:ℚ) v=4*off (u:ℚ) v)
    (circle : z^2+w^2=1) (test : corners (k*w)) :
    ∃ m n : ℤ, IsCoprime m n ∧ k*w*ht (m:ℚ) n=4*off (m:ℚ) n ∧
      (quartic u v m n*partner u v m n=0 ∨
      ∃ d : ℤ, Squarefree d ∧ d.natAbs ∣ (support u v).natAbs ∧
        IsSquare (d*quartic u v m n) ∧ IsSquare (d*partner u v m n)) := by
  obtain ⟨m,n,cp,test⟩ := (corners_iff_parameter _).mp test
  refine ⟨m,n,cp,test,?_⟩
  by_cases zero : quartic u v m n*partner u v m n=0
  · exact Or.inl zero
  · right
    apply signed_classes cp (mul_ne_zero_iff.mp zero).1
    apply Rat.isSquare_intCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨z*off (u:ℚ) v*ht (m:ℚ) n,?_⟩
    simpa [quartic,partner] using cover_equation base test circle

#print axioms signed_classes
#print axioms supported_lift
end MagicSquareCircleVariableSplit
