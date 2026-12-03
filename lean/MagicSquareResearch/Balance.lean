import MagicSquareResearch.Primitive
import MagicSquareResearch.Weighted

/-! Prime-power balance for the center of a primitive magic square of squares.
Compare Schwarz, “Refined prime-power block balance”. -/

namespace MagicSquareCenter

private theorem sq_four (n : ℕ) : n^2 % 4 = n % 2 := by
  rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
  · rw [h, show (k+k)^2 = 4*k^2 by ring]; simp; omega
  · rw [h, show (2*k+1)^2 = 4*(k^2+k)+1 by ring]; omega

private def CirclePoint (m d : ℤ) := ∃ r : ℤ, Odd r ∧ r^2+d^2=m^2

private theorem circlePoint_neg {m d : ℤ} (h : CirclePoint m d) : CirclePoint m (-d) := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,by simpa using h⟩

private theorem circlePoint_pair {e : ℕ} {d : ℤ} (ho : Odd e)
    (lo : PositiveSquare ((e : ℤ)^2-d)) (hi : PositiveSquare ((e : ℤ)^2+d)) :
    CirclePoint ((e : ℤ)^2) d := by
  obtain ⟨_,x,hx⟩ := lo
  obtain ⟨_,y,hy⟩ := hi
  have H : x^2+y^2=2*e^2 := by exact_mod_cast (show (x : ℤ)^2+(y : ℤ)^2=2*(e : ℤ)^2 by linarith)
  have he := Nat.odd_iff.mp ho
  have hx4 := sq_four x
  have hy4 := sq_four y
  have he4 := sq_four e
  have hx2 : x % 2 = 1 := by omega
  have hy2 : y % 2 = 1 := by omega
  have O : Odd (x*y) := (Nat.odd_iff.mpr hx2).mul (Nat.odd_iff.mpr hy2)
  have O' : Odd ((x : ℤ)*y) := by exact_mod_cast O
  refine ⟨(x : ℤ)*y,O',?_⟩
  have H' := congrArg₂ (· * ·) hx hy
  nlinarith only [H']

private theorem last_unit {p m Z C : ℤ} (hp : Prime p) (hm : p ∣ m) (hC : ¬p ∣ C)
    (hz : Z^2+C^2=m^2) : ¬p ∣ Z := by
  intro hZ
  apply hC
  apply hp.dvd_of_dvd_pow (n:=2)
  have h : m^2-Z^2=C^2 := by linarith
  rw [← h, pow_two, pow_two]
  exact dvd_sub (dvd_mul_of_dvd_left hm _) (dvd_mul_of_dvd_left hZ _)

private theorem four_direction_bound {p m a b : ℤ} {n : ℕ}
    (hp : Prime p) (h2 : ¬p ∣ 2) (hm : p ∣ m) (hE : p^n ∣ m^2) (pos : 0 < m)
    (pair : ¬(p ∣ a ∧ p ∣ b)) (na : a ≠ 0) (nb : b ≠ 0)
    (ca : CirclePoint m a) (cb : CirclePoint m b)
    (cs : CirclePoint m (a+b)) (ct : CirclePoint m (a-b)) : p^n < 3*m := by
  have plain {A B C : ℤ} (xa : CirclePoint m A) (xb : CirclePoint m B) (xc : CirclePoint m C)
      (u : ¬p ∣ A) (v : ¬p ∣ B) (w : ¬p ∣ C) (rel : A+B+C=0) : p^n < 3*m := by
    obtain ⟨X,ox,hx⟩ := xa
    obtain ⟨Y,oy,hy⟩ := xb
    obtain ⟨Z,oz,hz⟩ := xc
    exact three_unit_bound hp h2 u v w (last_unit hp hm w hz) hE hx hy hz ox oy oz pos rel
  have weighted {A B C : ℤ} (xa : CirclePoint m A) (xb : CirclePoint m B) (xc : CirclePoint m C)
      (u : ¬p ∣ A) (v : ¬p ∣ B) (w : ¬p ∣ C) (ne : B ≠ C) (rel : 2*A+B+C=0) : p^n < 3*m := by
    obtain ⟨X,_,hx⟩ := xa
    obtain ⟨Y,oy,hy⟩ := xb
    obtain ⟨Z,oz,hz⟩ := xc
    have := weighted_unit_bound hp h2 u v w (last_unit hp hm w hz) hE hx hy hz oy oz pos ne rel
    omega
  by_cases ha : p ∣ a
  · have ub : ¬p ∣ b := fun h => pair ⟨ha,h⟩
    apply weighted cb (circlePoint_neg cs) ct ub
    · simpa only [dvd_neg] using (fun hs => ub (by simpa using dvd_sub hs ha) : ¬p ∣ a+b)
    · intro ht; exact ub (by simpa using dvd_sub ha ht)
    · omega
    · ring
  by_cases hb : p ∣ b
  · apply weighted ca (circlePoint_neg cs) (circlePoint_neg ct) ha
    · simpa only [dvd_neg] using (fun hs => ha (by simpa using dvd_sub hs hb) : ¬p ∣ a+b)
    · simpa only [dvd_neg] using (fun ht => ha (by simpa using dvd_add ht hb) : ¬p ∣ a-b)
    · omega
    · ring
  by_cases hs : p ∣ a+b
  · have ut : ¬p ∣ a-b := by
      intro ht
      have hh : p ∣ 2*a := by
        rw [show 2*a = (a+b)+(a-b) by ring]
        exact dvd_add hs ht
      exact ha ((hp.dvd_or_dvd hh).resolve_left h2)
    exact plain ca (circlePoint_neg cb) (circlePoint_neg ct) ha (by simpa only [dvd_neg] using hb) (by simpa only [dvd_neg] using ut) (by ring)
  · exact plain ca cb (circlePoint_neg cs) ha hb (by simpa only [dvd_neg] using hs) (by ring)

/-- Every prime power dividing a primitive center root is bounded in terms of
the complementary factor, with no bound on the center or its factorization. -/
theorem primitive_prime_power_balance {e p k h : ℕ} {a b : ℤ}
    (he : 0 < e) (hp : p.Prime) (hk : 0 < k) (fac : e = p^k*h)
    (hinj : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (prim : Primitive (grid ((e : ℤ)^2) a b)) : (p^k)^2 < 3*h^2 := by
  have pe : p ∣ e := fac ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega : k ≠ 0)) _
  have odd := primitive_center_odd prim sq
  have h2 : ¬(p : ℤ) ∣ 2 := by
    intro ht
    have ht' : p ∣ 2 := by exact_mod_cast ht
    have pp : p = 2 := (Nat.dvd_prime Nat.prime_two).mp ht' |>.resolve_left hp.ne_one
    subst p
    have hh := Nat.odd_iff.mp odd
    omega
  have na : a ≠ 0 := by
    intro h
    have := (hinj (show grid ((e : ℤ)^2) a b 0 0 = grid ((e : ℤ)^2) a b 1 1 by simp [grid,h])).1
    contradiction
  have nb : b ≠ 0 := by
    intro h
    have := (hinj (show grid ((e : ℤ)^2) a b 0 2 = grid ((e : ℤ)^2) a b 1 1 by simp [grid,h])).1
    contradiction
  have F : (e : ℤ) = (p : ℤ)^k*(h : ℤ) := by exact_mod_cast fac
  have hE : (p : ℤ)^(4*k) ∣ ((e : ℤ)^2)^2 := by
    refine ⟨(h : ℤ)^4, ?_⟩
    rw [F,Nat.mul_comm 4 k,pow_mul]; ring
  have bound := four_direction_bound (p:=(p : ℤ)) (m:=(e : ℤ)^2)
    (n:=4*k) (a:=a) (b:=b) (Nat.prime_iff_prime_int.mp hp) h2
    (by rw [pow_two]; exact dvd_mul_of_dvd_left (by exact_mod_cast pe) _) hE
    (by positivity) (primitive_center_prime_not_dvd_both_offsets prim hp pe) na nb
    (circlePoint_pair odd (by simpa [grid] using sq 2 2) (by simpa [grid] using sq 0 0))
    (circlePoint_pair odd (by simpa [grid] using sq 2 0) (by simpa [grid] using sq 0 2))
    (circlePoint_pair odd (by simpa [grid,sub_add_eq_sub_sub] using sq 0 1) (by simpa [grid,add_assoc] using sq 2 1))
    (circlePoint_pair odd (by simpa [grid,sub_sub_eq_add_sub,sub_eq_add_neg,add_comm,add_assoc,add_left_comm] using sq 1 0)
      (by simpa [grid,sub_eq_add_neg,add_assoc] using sq 1 2))
  have bn : p^(4*k) < 3*e^2 := by exact_mod_cast bound
  rw [fac,Nat.mul_comm 4 k,pow_mul,mul_pow] at bn
  apply Nat.lt_of_mul_lt_mul_left (a := (p^k)^2)
  nlinarith only [bn]

#print axioms primitive_prime_power_balance

end MagicSquareCenter
