import MagicSquareResearch.CircleVariableSplitSupport

/-! Uniform restrictions at 2 and 5 for the variable covers. -/
namespace MagicSquareCircleVariableSplit

private theorem cast_square (N : ℕ) {d f : ℤ} (h : IsSquare (d*f)) :
    IsSquare ((d : ZMod N)*(f:ZMod N)) := by
  obtain ⟨r,H⟩ := h.exists_sq
  exact (isSquare_iff_exists_sq _).mpr ⟨r,by simpa using congrArg (fun z : ℤ => (z:ZMod N)) H⟩

private theorem odd_square {m : ℤ} (h : Odd m) : (m:ZMod 8)^2=1 := by
  obtain ⟨a,rfl⟩ := h
  push_cast
  exact (by decide +kernel : ∀ a : ZMod 8, (2*a+1)^2=1) a

private theorem odd_primitive {m n : ℤ} (cop : IsCoprime m n) : Odd m ∨ Odd n := by
  by_contra! h
  have em : Even m := Int.not_odd_iff_even.mp h.1
  have en : Even n := Int.not_odd_iff_even.mp h.2
  have hu := cop.isUnit_of_dvd' (even_iff_two_dvd.mp em) (even_iff_two_dvd.mp en)
  exact (by decide : ¬ (2:ℤ) ∣ 1) (isUnit_iff_dvd_one.mp hu)

theorem dyadic_character {u v m n d : ℤ} (odd : Odd (u+v)) (cop : IsCoprime m n)
    (od : Odd d) (a : IsSquare (d*quartic u v m n)) (b : IsSquare (d*partner u v m n)) :
    (d:ZMod 8)=1 ∨ (d:ZMod 8)= -1 := by
  have tab : ∀ u v m n d : ZMod 8, (u+v)^2=1 → (m^2=1 ∨ n^2=1) → d^2=1 →
      IsSquare (d*quartic u v m n) → IsSquare (d*partner u v m n) → d=1 ∨ d= -1 := by
    unfold quartic partner IsSquare
    decide +kernel
  exact tab u v m n d (by simpa using odd_square odd)
    ((odd_primitive cop).imp odd_square odd_square) (odd_square od)
    (by simpa [quartic] using cast_square 8 a) (by simpa [partner,quartic] using cast_square 8 b)

theorem five_character {u v m n d : ℤ} (hyp : (u:ZMod 5)^2+(v:ZMod 5)^2≠0)
    (cop : IsCoprime m n) (a : IsSquare (d*quartic u v m n))
    (b : IsSquare (d*partner u v m n)) : IsSquare (d:ZMod 5) := by
  have tab : ∀ u v m n d : ZMod 5, u^2+v^2≠0 → (m≠0 ∨ n≠0) →
      IsSquare (d*quartic u v m n) → IsSquare (d*partner u v m n) → IsSquare d := by
    unfold partner quartic IsSquare
    decide +kernel
  have prim : (m:ZMod 5)≠0 ∨ (n:ZMod 5)≠0 := by
    obtain ⟨x,y,h⟩ := cop
    have H := congrArg (fun t:ℤ => (t:ZMod 5)) h
    push_cast at H
    by_contra! ht
    simp only [ht.1,ht.2,mul_zero,add_zero] at H
    exact (by decide : (0:ZMod 5)≠1) H
  exact tab u v m n d hyp prim (by simpa [quartic] using cast_square 5 a)
    (by simpa [partner,quartic] using cast_square 5 b)

#print axioms dyadic_character
#print axioms five_character
end MagicSquareCircleVariableSplit
