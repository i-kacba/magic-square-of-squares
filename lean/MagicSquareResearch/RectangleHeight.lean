import MagicSquareResearch.Primitive

/-! Arithmetic identities for the four rectangle maps of a fixed slope. -/

namespace MagicSquareRectangleHeight

open MagicSquareCenter

def quartic (A B X : ℚ) : ℚ := X*(X+A)*(X+B)*(X+A+B)

/-- Square roots normalized by the center give the four-factor product
without requiring the common square class to be trivial. -/
theorem rectangle_radical_product {x k₁ k₂ k₃ k₄ r₁ r₂ r₃ r₄ : ℚ}
    (hx : x ≠ 0) (h₁ : r₁^2 = (x+k₁)/x) (h₂ : r₂^2 = (x+k₂)/x)
    (h₃ : r₃^2 = (x+k₃)/x) (h₄ : r₄^2 = (x+k₄)/x) :
    (x^2*(r₁*r₂*r₃*r₄))^2 = (x+k₁)*(x+k₂)*(x+k₃)*(x+k₄) := by
  simp only [mul_pow, h₁, h₂, h₃, h₄]
  field_simp [hx]

/-- Reflection preserves the quartic and interchanges its two outer ranges. -/
theorem rectangle_reflection (A B X : ℚ) :
    quartic A B (-A-B-X) = quartic A B X := by
  unfold quartic
  ring

/-- The eight rectangle and reflected abscissae are outside the four roots,
and all twelve can be listed in strict increasing order. -/
theorem rectangle_abscissae_chain {A B x : ℚ}
    (hA : 0 < A) (hAB : A < B) (hx : A+B < x) :
    -A-B-x < -B-x ∧ -B-x < -A-x ∧ -A-x < -x ∧ -x < -A-B ∧
    -A-B < -B ∧ -B < -A ∧ -A < 0 ∧
    0 < x-A-B ∧ x-A-B < x-B ∧ x-B < x-A ∧ x-A < x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Sending the branch point at zero to infinity gives the rectangular
Weierstrass equation. -/
theorem rectangle_weierstrass {A B X Y : ℚ} (hX : X ≠ 0) (hY : Y^2 = quartic A B X) :
    let D := A*B*(A+B)
    let U := A*B+D/X
    let V := D*Y/X^2
    V^2 = U*(U+A^2)*(U+B^2) := by
  dsimp
  rw [div_pow, mul_pow, hY]
  unfold quartic
  field_simp [hX]
  ring

/-- For the primitive grid the square of the center root is coprime to
the common scale of the offsets. -/
theorem primitive_scale_reduced {e g : ℕ} {A B : ℤ}
    (hprim : Primitive (grid ((e : ℤ)^2) ((g : ℤ)*A) ((g : ℤ)*B))) :
    (e^2).Coprime g := by
  apply (Nat.coprime_pow_left_iff (by decide : 0 < 2) e g).2
  apply Nat.coprime_iff_gcd_eq_one.mpr
  by_contra h
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd h
  have hpe := dvd_trans hpg (Nat.gcd_dvd_left e g)
  have hpg' : (p : ℤ) ∣ (g : ℤ) := by exact_mod_cast (dvd_trans hpg (Nat.gcd_dvd_right e g))
  exact (primitive_center_prime_not_dvd_both_offsets hprim hp hpe)
    ⟨dvd_mul_of_dvd_left hpg' _, dvd_mul_of_dvd_left hpg' _⟩

/-- Exact rectangle parameters for the three displayed roots of Singh's
published high-rank example. The curve's rank is a literature input. -/
theorem singh_rectangle_parameters :
    (387480259524520325140 : ℤ)-358121224317819681115 = 5418397845^2 ∧
    (387480259524520325140 : ℤ)-(-745601483842340006256) = 33661279586^2 ∧
    Nat.Coprime 5418397845 33661279586 ∧
    (33661279586 : ℕ) ≠ 2*5418397845 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  decide

def recordX : Fin 6 → ℤ := ![-241652119164165652005, -82522308329946292962,
  -754439083861230370482, -266915664770251587090, -31323169140005518825,
  -795243083965660761970]

def recordY : Fin 6 → ℤ := ![6762491906113320449390552536470,
  2146850750778671846099875646886, 14391956512473637357139777334294,
  7410904118898808435591414220490, 260352418718251806272192325900,
  14344523793045553961125544157270]

def recordPrimes : Fin 5 → ℕ := ![2, 3, 5, 7, 11]

def recordValuations : Fin 5 → Fin 6 → ℕ :=
  ![![0,1,1,1,0,1], ![3,1,1,1,0,0], ![1,0,0,1,2,1], ![1,1,0,1,1,1], ![0,2,1,2,0,1]]

/-- Six points on the rectangular model with its specified origin. -/
theorem singh_six_point_coordinates : ∀ i : Fin 6,
    recordX i < 0 ∧ recordY i ^ 2 =
      recordX i * (recordX i + 5418397845^2) * (recordX i + 33661279586^2) := by
  decide

/-- Exact divisibility witnesses for five prime valuations of the six x-coordinates. -/
theorem singh_valuation_certificate : ∀ (j : Fin 5) (i : Fin 6),
    recordPrimes j ^ recordValuations j i ∣ (recordX i).natAbs ∧
      ¬ recordPrimes j ^ (recordValuations j i + 1) ∣ (recordX i).natAbs := by
  decide

/-- The signs and the five valuation rows have trivial kernel over F₂. -/
theorem singh_kummer_matrix : ∀ a b c d e f : ZMod 2,
    a+b+c+d+e+f = 0 → b+c+d+f = 0 → a+b+c+d = 0 →
    a+d+f = 0 → a+b+d+e+f = 0 → c+f = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  decide

#print axioms singh_six_point_coordinates
#print axioms singh_valuation_certificate
#print axioms singh_kummer_matrix
#print axioms singh_rectangle_parameters
#print axioms rectangle_radical_product
#print axioms rectangle_reflection
#print axioms rectangle_abscissae_chain
#print axioms rectangle_weierstrass
#print axioms primitive_scale_reduced

end MagicSquareRectangleHeight
