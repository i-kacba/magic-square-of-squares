import MagicSquareResearch.Circle34225Factors
import Mathlib.Data.ZMod.Units

/-! Finite common-parameter tests for the two positive secondary factor classes. -/
namespace Circle34225
open MagicSquareCircle289Twist (products mem_products)

private def Fits {N : ℕ} (d e f : ℕ) (u v : ZMod N) : Prop :=
  IsSquare ((d:ZMod N)*(L 13 4 u v * L 4 13 u v)) ∧
  (∃ r : ZMod N, L 17 9 u v=e*r^2) ∧ (∃ s : ZMod N, L 9 17 u v=f*s^2)

private def LocalRow (N d e f : ℕ) : Prop :=
  ∃ x : ZMod N, Fits d e f x 1 ∨ Fits d e f 1 x

private instance (N d e f : ℕ) [NeZero N] : Decidable (LocalRow N d e f) := by
  unfold LocalRow Fits
  infer_instance

private theorem local_row {p g d e f : ℕ} (pp : p.Prime) (eg : 0<g) (row : SecondaryRow d e f) :
    LocalRow (p^g) d e f := by
  let N := p^g
  let _ : NeZero N := ⟨pow_ne_zero _ pp.ne_zero⟩
  let F := ZMod N
  obtain ⟨m,n,r,s,q,cp,A,B,C⟩ := row.has_coordinates
  have a : (d:F)*(L 13 4 (m:F) n*L 4 13 (m:F) n)=(q:F)^2 := by
    simpa [F,N,L] using congrArg (fun z : ℤ => (z:F)) A
  have b : L 17 9 (m:F) n=(e:F)*(r:F)^2 := by
    simpa [F,N,L] using congrArg (fun z : ℤ => (z:F)) B
  have c : L 9 17 (m:F) n=(f:F)*(s:F)^2 := by
    simpa [F,N,L] using congrArg (fun z : ℤ => (z:F)) C
  have scale (t : F) : Fits d e f ((m:F)*t) ((n:F)*t) := by
    refine ⟨(isSquare_iff_exists_sq _).mpr ⟨(q:F)*t^2,?_⟩,⟨(r:F)*t,?_⟩,⟨(s:F)*t,?_⟩⟩ <;>
      unfold L at * 
    · linear_combination t^4*a
    · linear_combination t^2*b
    · linear_combination t^2*c
  have unit (z : ℤ) : IsUnit (z:F) ↔ ¬p∣z.natAbs := by
    have H := ZMod.isUnit_natCast_iff_not_dvd_pow (a:=z.natAbs) pp eg
    rw [←Int.cast_natCast,Int.natCast_natAbs] at H
    rcases le_or_gt 0 z with pos|neg
    · simpa only [abs_of_nonneg pos] using H
    · simpa only [abs_of_neg neg,Int.cast_neg,IsUnit.neg_iff] using H
  have units : IsUnit (m:F) ∨ IsUnit (n:F) := by
    rw [unit,unit]; by_contra! h
    exact pp.not_dvd_one ((Int.isCoprime_iff_nat_coprime.mp cp).gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
  have inv (z : F) (hz : IsUnit z) : ∃ t : F, z*t=1 := by
    obtain ⟨v,rfl⟩ := hz
    exact ⟨↑v⁻¹,by simp⟩
  rcases units with h|h
  · obtain ⟨t,ht⟩ := inv m h
    exact ⟨(n:F)*t,Or.inr (by simpa only [ht] using scale t)⟩
  · obtain ⟨t,ht⟩ := inv n h
    exact ⟨(m:F)*t,Or.inl (by simpa only [ht] using scale t)⟩

private def ps (d : ℕ) := if d=1 then [2,5,13,37] else [2,5,13,37,257]

theorem positive_classes {d e f : ℕ} (D : d=1 ∨ d=257) (es : Squarefree e) (fs : Squarefree f)
    (ed : e∣d*(208*370)) (fd : f∣d*(208*370)) (sq : IsSquare (d*e*f)) (r : SecondaryRow d e f) :
    (d=1 ∧ e=1 ∧ f=1) ∨ (d=257 ∧ e=47545 ∧ f=185) := by
  have mem {v : ℕ} (sf : Squarefree v) (dv : v∣d*(208*370)) : v∈products (ps d) := by
    apply mem_products (by rcases D with h|h <;> rw [h] <;> decide +kernel)
    apply (sf.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp
    apply dv.trans
    rcases D with h|h <;> rw [h] <;> decide +kernel
  have tab : ∀ D ∈ [1,257], ∀ e∈products (ps D), ∀ f∈products (ps D),
    IsSquare (D*e*f) → LocalRow 32 D e f → LocalRow 3 D e f → LocalRow 17 D e f →
    LocalRow 125 D e f → (D=1 ∧ e=1 ∧ f=1) ∨ (D=257 ∧ e=47545 ∧ f=185) := by decide +kernel
  exact tab d (by simpa using D) e (mem es ed) f (mem fs fd) sq
    (local_row (p:=2) (g:=5) (by decide) (by decide) r) (local_row (p:=3) (g:=1) (by decide) (by decide) r)
    (local_row (p:=17) (g:=1) (by decide) (by decide) r) (local_row (p:=5) (g:=3) (by decide) (by decide) r)

end Circle34225
