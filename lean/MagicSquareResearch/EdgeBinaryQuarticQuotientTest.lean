import MagicSquareResearch.EdgeBinaryQuarticEdgeContent

/-! The finite Gaussian quotients of the balanced edge and their phase test. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open ThreePrimeResidual

def quotient900 (r i : ℕ) : Prop :=
  (r=0 ∧ i=30) ∨ (r=30 ∧ i=0) ∨ (r=18 ∧ i=24) ∨ (r=24 ∧ i=18)

def quotient1600 (r i : ℕ) : Prop :=
  (r=0 ∧ i=40) ∨ (r=40 ∧ i=0) ∨ (r=24 ∧ i=32) ∨ (r=32 ∧ i=24)

private theorem classify900 : ∀ a b : Fin 41,
    a.val^2+b.val^2=900 → quotient900 a.val b.val := by
  unfold quotient900
  decide +kernel

private theorem classify1600 : ∀ a b : Fin 41,
    a.val^2+b.val^2=1600 → quotient1600 a.val b.val := by
  unfold quotient1600
  decide +kernel

private theorem abs_norm_data {q : G} {N : ℕ} (h : normZ q=(N:ℤ)) (cap : N≤1600) :
    q.re.natAbs<41 ∧ q.im.natAbs<41 ∧ q.re.natAbs^2+q.im.natAbs^2=N := by
  have E := congrArg Int.natAbs h
  simp only [normZ, Int.natAbs_add_of_nonneg (sq_nonneg _) (sq_nonneg _),
    Int.natAbs_pow,Int.natAbs_natCast] at E
  refine ⟨?_,?_,E⟩ <;> by_contra! h
  · have := Nat.pow_le_pow_left h 2
    norm_num at this
    omega
  · have := Nat.pow_le_pow_left h 2
    norm_num at this
    omega

theorem norm_900_quotients {q : G} (h : normZ q=900) : quotient900 q.re.natAbs q.im.natAbs := by
  obtain ⟨a,b,e⟩ := abs_norm_data (N:=900) h (by decide)
  exact classify900 ⟨_,a⟩ ⟨_,b⟩ e

theorem norm_1600_quotients {q : G} (h : normZ q=1600) :
    quotient1600 q.re.natAbs q.im.natAbs := by
  obtain ⟨a,b,e⟩ := abs_norm_data (N:=1600) h (by decide)
  exact classify1600 ⟨_,a⟩ ⟨_,b⟩ e

private theorem no_five_in_24_square {k : ℕ} (no5 : ¬5∣k) :
    ¬ (5:ℤ) ∣ 24*(k:ℤ)^2 := by
  intro h
  have d : 5 ∣ 24*k^2 := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using (Int.natCast_dvd.mp h)
  exact no5 (Nat.prime_five.dvd_of_dvd_pow ((Nat.prime_five.dvd_mul.mp d).resolve_left (by decide)))

/-- The nonzero fixed edge at 5 excludes both axial Gaussian quotients. -/
theorem balanced_edge_nonaxial_quotients {g q : G} {k : ℕ} (no5 : ¬5∣k)
    (im : (g^2*q).im=24*(k:ℤ)^2) :
    (normZ q=900 → (q.re.natAbs=18 ∧ q.im.natAbs=24) ∨
      (q.re.natAbs=24 ∧ q.im.natAbs=18)) ∧
    (normZ q=1600 → (q.re.natAbs=24 ∧ q.im.natAbs=32) ∨
      (q.re.natAbs=32 ∧ q.im.natAbs=24)) := by
  have split : ¬ (5∣q.re.natAbs ∧ 5∣q.im.natAbs) := by
    rintro ⟨r,i⟩
    apply no_five_in_24_square no5
    rw [←im,Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr i) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr r) _)
  constructor
  · intro hn
    rcases norm_900_quotients hn with h|h|h|h
    · exact (split (by rw [h.1,h.2]; decide)).elim
    · exact (split (by rw [h.1,h.2]; decide)).elim
    · exact Or.inl h
    · exact Or.inr h
  · intro hn
    rcases norm_1600_quotients hn with h|h|h|h
    · exact (split (by rw [h.1,h.2]; decide)).elim
    · exact (split (by rw [h.1,h.2]; decide)).elim
    · exact Or.inl h
    · exact Or.inr h

private theorem offset_content_at_five {w : G} {f : ℕ}
    (hn : normZ w=(5*(f:ℤ))^2) (d : (5:ℤ)∣offset w) : (25:ℤ)∣offset w := by
  let p : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
  have I : offset w=2*w.re*w.im := by simp [offset,pow_two,Zsqrtd.im_mul]; ring
  have D : (5:ℤ)∣w.re*w.im := by
    rw [I,mul_assoc] at d
    exact (p.dvd_mul.mp d).resolve_left (by decide)
  have N : (5:ℤ)∣w.re^2+w.im^2 := by
    change (5:ℤ)∣normZ w
    rw [hn]
    exact (dvd_mul_right _ _).trans (dvd_pow_self _ (by decide : 2≠0))
  have a : (5:ℤ)∣w.re := by
    rcases p.dvd_mul.mp D with hr|hi
    · exact hr
    · apply p.dvd_of_dvd_pow (n:=2)
      convert dvd_sub N (hi.trans (dvd_pow_self _ (by decide : 2≠0))) using 1
      ring
  have b : (5:ℤ)∣w.im := by
    apply p.dvd_of_dvd_pow (n:=2)
    convert dvd_sub N (a.trans (dvd_pow_self _ (by decide : 2≠0))) using 1
    ring
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨2*x*y,by rw [I,hx,hy]; ring⟩

private theorem abs_offset_forbidden {w : G} {f k c : ℕ}
    (hn : normZ w=(5*(f:ℤ))^2) (no5 : ¬5∣k)
    (cases : c=15 ∨ c=20) :
    |offset w| ≠ (c:ℤ)*(k:ℤ)^4 := by
  intro e
  have C : (5:ℤ)∣(c:ℤ) := by rcases cases with rfl|rfl <;> decide
  have H : (5:ℤ)∣|offset w| := by rw [e]; exact dvd_mul_of_dvd_left C _
  have G := offset_content_at_five hn ((dvd_abs _ _).mp H)
  have N : 25∣c*k^4 := by
    have D := (dvd_abs _ _).mpr G
    rw [e] at D
    simpa [Int.natAbs_mul,Int.natAbs_pow] using (Int.natCast_dvd.mp D)
  rcases cases with rfl|rfl
  · have O : 5∣3*k^4 := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0<5)).mp
      convert N using 1 <;> ring
    exact no5 (Nat.prime_five.dvd_of_dvd_pow ((Nat.prime_five.dvd_mul.mp O).resolve_left (by decide)))
  · have O : 5∣4*k^4 := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0<5)).mp
      convert N using 1 <;> ring
    exact no5 (Nat.prime_five.dvd_of_dvd_pow ((Nat.prime_five.dvd_mul.mp O).resolve_left (by decide)))

/-- After restoring the common Gaussian square, neither candidate
normalized sum phase collides with any physical phase. An equality of
absolute imaginary parts would force exactly one factor of 5 in an offset. -/
theorem balanced_sum_phase_separate {w g q : G} {F k f c : ℕ}
    (Fpos : 0<F) (kp : 0<k) (height : f=F*k) (no5 : ¬5∣k)
    (cases : c=30 ∨ c=40) (hn : normZ w=(5*(f:ℤ))^2)
    (im : (g^2*q).im=24*(k:ℤ)^2) :
    |((g^2*q).im:ℚ)/((c:ℚ)*(F:ℚ)^2)| ≠ |(offset w:ℚ)/(5*(f:ℚ))^2| := by
  intro eq
  have cp : 0<(c:ℚ) := by rcases cases with rfl|rfl <;> norm_num
  have F0 : (F:ℚ)≠0 := by positivity
  have k0 : (k:ℚ)≠0 := by positivity
  have castf : (f:ℚ)=(F:ℚ)*(k:ℚ) := by exact_mod_cast height
  rw [abs_div,abs_div,abs_of_pos (show 0<(c:ℚ)*(F:ℚ)^2 by positivity),
    abs_of_pos (show 0<(5*(f:ℚ))^2 by rw [castf]; positivity),castf] at eq
  have iq := congrArg (fun z : ℤ => (z:ℚ)) im
  push_cast at iq
  rw [iq,abs_of_nonneg (by positivity)] at eq
  have H := (div_eq_div_iff (mul_ne_zero cp.ne' (pow_ne_zero _ F0))
    (by positivity : (5*((F:ℚ)*(k:ℚ)))^2≠0)).mp eq
  have J : |(offset w:ℚ)| * (c:ℚ)=600*(k:ℚ)^4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 F0)
    linear_combination -H
  rcases cases with rfl|rfl
  · have E : |offset w|=(20:ℤ)*(k:ℤ)^4 := by
      have Q : |(offset w:ℚ)|=20*(k:ℚ)^4 := by linear_combination J/30
      exact_mod_cast Q
    exact abs_offset_forbidden hn no5 (Or.inr rfl) E
  · have E : |offset w|=(15:ℤ)*(k:ℤ)^4 := by
      have Q : |(offset w:ℚ)|=15*(k:ℚ)^4 := by linear_combination J/40
      exact_mod_cast Q
    exact abs_offset_forbidden hn no5 (Or.inl rfl) E

#print axioms norm_900_quotients
#print axioms norm_1600_quotients
#print axioms balanced_edge_nonaxial_quotients
#print axioms balanced_sum_phase_separate

end MagicSquareCenter.EdgeBinaryQuartic
