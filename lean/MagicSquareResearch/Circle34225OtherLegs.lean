import MagicSquareResearch.Circle34225Endpoint

/-! Primitive leg pairs at 34225 and the symmetries of the two physical corner tests. -/
namespace Circle34225Other
open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCenter MagicSquareCoupled

def Other (T : Triangle) : Prop := T.h=34225 ∧ (T.a.natAbs=20064 ∨ T.b.natAbs=20064)

def Legs (T : Triangle) (a b : ℕ) : Prop :=
  (T.a.natAbs=a ∧ T.b.natAbs=b) ∨ (T.b.natAbs=a ∧ T.a.natAbs=b)

theorem primitive_legs (T : Triangle) (ht : T.h=34225) :
    Legs T 12593 31824 ∨ Legs T 27727 20064 := by
  obtain ⟨m,n,H,legs⟩ := euclid T
  rw [ht] at H
  let A := m.natAbs
  let B := n.natAbs
  have circ : A^2+B^2=34225 := by
    exact_mod_cast (show (A:ℤ)^2+(B:ℤ)^2=34225 by simpa [A,B,Int.natCast_natAbs,sq_abs] using H.symm)
  have bd : A<186 := by nlinarith only [circ,Nat.zero_le (B^2)]
  have rad : (34225-A^2).sqrt=B := by rw [show 34225-A^2=B^2 by omega,Nat.sqrt_eq']
  have nc (p : ℕ) (pp : p.Prime) : ¬(p∣A ∧ p∣B) := by
    rintro ⟨hm,hn⟩
    have dm : (p:ℤ)∣m := Int.natCast_dvd.mpr hm
    have dn : (p:ℤ)∣n := Int.natCast_dvd.mpr hn
    have a := dvd_sub (dvd_pow dm (by decide : 2≠0)) (dvd_pow dn (by decide : 2≠0))
    have b : (p:ℤ)∣2*m*n := dvd_mul_of_dvd_right dn _
    apply T.primitive p pp
    rcases legs with l|l <;> rw [l.1,l.2]
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  have tab : ∀ i : Fin 186, let a:=i.val; let b:=(34225-a^2).sqrt
    a^2+b^2=34225 → ¬(5∣a ∧ 5∣b) → ¬(37∣a ∧ 37∣b) →
    (((a:ℤ)^2-(b:ℤ)^2).natAbs=12593 ∧ 2*a*b=31824) ∨
    (((a:ℤ)^2-(b:ℤ)^2).natAbs=27727 ∧ 2*a*b=20064) := by decide +kernel
  have r := tab ⟨A,bd⟩
  dsimp only at r
  rw [rad] at r
  have z := r circ (nc 5 (by decide)) (nc 37 (by decide))
  have a : ((A:ℤ)^2-(B:ℤ)^2).natAbs=(m^2-n^2).natAbs := by simp [A,B,sq_abs]
  have b : (2*m*n).natAbs=2*A*B := by simp [A,B,Int.natAbs_mul]
  rw [a,←b] at z
  rcases legs with l|l <;> rcases z with z|z
  · exact Or.inl (Or.inl (by rw [l.1,l.2]; exact z))
  · exact Or.inr (Or.inl (by rw [l.1,l.2]; exact z))
  · exact Or.inl (Or.inr (by rw [l.1,l.2]; exact z))
  · exact Or.inr (Or.inr (by rw [l.1,l.2]; exact z))

theorem marks (T : Triangle) (ht : T.h=34225) : Circle34225.Marked T ∨ Other T := by
  rcases primitive_legs T ht with (z|z)|(z|z)
  · exact Or.inl ⟨ht,Or.inr z.2⟩
  · exact Or.inl ⟨ht,Or.inl z.2⟩
  · exact Or.inr ⟨ht,Or.inr z.2⟩
  · exact Or.inr ⟨ht,Or.inl z.2⟩

def Physical (a b z w : ℚ) : Prop := corners (a*z/34225) ∧ corners (b*w/34225)

theorem simultaneous_swap (a b z w : ℚ) : Physical a b z w ↔ Physical b a w z := and_comm

theorem signs (a b z w : ℚ) :
    (Physical (-a) b z w ↔ Physical a b z w) ∧ (Physical a (-b) z w ↔ Physical a b z w) := by
  have neg (t : ℚ) : corners (-t) ↔ corners t := by simp [corners,sub_eq_add_neg,and_comm]
  simp only [Physical,neg_mul,neg_div,neg,and_self]

/-- At the same second triangle, a bare leg swap changes the tests. -/
theorem bare_swap_control : Physical 27727 20064 0 1 ∧ ¬Physical 20064 27727 0 1 := by
  norm_num [Physical,corners]

end Circle34225Other
