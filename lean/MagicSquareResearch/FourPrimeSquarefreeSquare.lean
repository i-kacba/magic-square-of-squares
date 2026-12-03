import MagicSquareResearch.FourPrimeSquarefreeDominant
import MagicSquareResearch.FourPrimeSquarefreeUnit

/-! The four-row signature supplied by an original primitive square. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter

/-- A common orientation on a triple is impossible if any row is full there. -/
theorem triple_frustrated_with_full {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (o i : Fin 4)
    (full : ∀ t, M (retained o t) i≠1) (flip : Fin 3 → Bool) (s : Fin 4 → Bool) :
    ¬∀ t l, 1≤exponent (s l) (oriented (flip t) (M (retained o t)) l) := by
  intro one
  let n (l : Fin 4) := 1 + (if l=i then 1 else 0 : ℕ)
  have both : ∀ (b s : Bool) (d : Digit), d≠1 →
      1≤exponent s (if b then d else complement d) → 2≤exponent s (if b then d else complement d) := by decide
  have bound := triple_content H A S distinct o flip s n (by
    intro t l
    by_cases eq : l=i
    · subst l
      have u := one t i
      cases B : flip t
      · simpa [n,oriented,B] using both false (s i) _ (full t) (by simpa [oriented,B] using u)
      · simpa [n,oriented,B] using both true (s i) _ (full t) (by simpa [oriented,B] using u)
    · simpa [n,eq] using one t l)
  have extra : (∏ l, (p l:ℤ)^(if l=i then 1 else 0 : ℕ)) = p i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro l _ ne; simp [ne]
    · simp
  have val : (∏ l, (p l:ℤ)^n l) = e*(p i:ℤ) := by
    simp only [n,pow_add,pow_one,Finset.prod_mul_distrib,extra,H.center,Nat.cast_prod]
  rw [val,mul_pow] at bound
  have hp : (2:ℤ)≤p i := by exact_mod_cast (H.prime i).two_le
  have low : (3:ℤ)≤(p i:ℤ)^2 := by nlinarith
  have big := mul_le_mul_of_nonneg_left low (sq_nonneg (e:ℤ))
  split at bound <;> nlinarith only [big,bound,sq_nonneg (e:ℤ)]

/-- Several exceptional primes may select the same physical pair. Their
whole squared product must divide its signed displacement. -/
theorem shared_column_divisor {p a M x y} (A : Factors p a) (S : Aligned a M x y) (j : Fin 4)
    (T : Finset (Fin 4)) (starred : ∀ i∈T, M j i=1) :
    ((∏ i ∈ T, p i : ℕ):ℤ)^2 ∣ directions x y j := by
  let f (i : Fin 4) : G := if i∈T then (p i:G) else 1
  have localD (i) : f i ∣ part (a i) (M j i) := by
    by_cases m : i∈T
    · dsimp only [f]
      rw [if_pos m,starred i m,←Int.cast_natCast,←A.norm,normZ_eq,Zsqrtd.norm_eq_mul_conj]
      exact dvd_refl _
    · simp [f,m]
  have div : ((∏ i ∈ T, p i : ℕ):G) ∣ word a (M j) := by
    simpa [f,Finset.prod_ite,word] using (Finset.prod_dvd_prod_of_dvd (s:=Finset.univ) f _ (fun i _ => localD i))
  have D := FullPrime.rational_square_divides_offset div
  rcases abs_eq_abs.mp (S j).symm with h|h <;> rw [h]
  · exact D
  · exact dvd_neg.mpr D

structure Necessary (e : ℕ) (p : Fin 4 → ℕ) (M : Signature) (x y : ℤ) : Prop where
  incidence : ∀ i j, M j i=1 ↔ (p i:ℤ) ∣ directions x y j
  unique : ∀ i, AtMostOne (fun j => M j i=1)
  noncentral : ∀ j, ¬∀ i, M j i=1
  distinct : ∀ i j, (M i=M j ∨ M i=fun l => complement (M j l)) → i=j
  frustrated : ∀ (flip s : Fin 4 → Bool), ¬∀ j i, 1≤exponent (s i) (oriented (flip j) (M j) i)
  frustratedTriple : ∀ o i, (∀ t, M (retained o t) i≠1) → ∀ (flip : Fin 3 → Bool) (s : Fin 4 → Bool),
    ¬∀ t l, 1≤exponent (s l) (oriented (flip t) (M (retained o t)) l)
  collision : ∀ j T, (∀ i∈T, M j i=1) → ((∏ i ∈ T, p i : ℕ):ℤ)^2 ∣ directions x y j
  alternatives :
    ((∀ j i, M j i≠1) ∧ LinearIndependent (ZMod 3) (fun j i => (pureSign M j i : ZMod 3)) ∧
       ∀ i, 29≤p i ∧ (p i)^2<e) ∨ ∃ j i, M j i=1

/-- Both original corner offsets and both edge offsets are retained. The
alternative states exactly which hypotheses the all-unit branch must meet. -/
theorem square_signature {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 4 → ℕ} (center : g 1 1=(e:ℤ)^2) (H : Support e p) :
    let x := g 0 0 - g 1 1
    let y := g 0 2 - g 1 1
    ∃ (a : Fin 4 → G) (M : Signature), Factors p a ∧ Aligned a M x y ∧ Necessary e p M x y := by
  let x := g 0 0-g 1 1
  let y := g 0 2-g 1 1
  have board : g=grid ((e:ℤ)^2) x y := ((lines_iff g s).mp lines).2.trans (congrArg (fun m => grid m x y) center)
  have P := board ▸ prim; have D := board ▸ distinct; have Q := board ▸ sq
  obtain ⟨a,M,A,S⟩ := grid_words H P Q
  refine ⟨a,M,A,S,balanced_iff H A S,unique_in_row H A P S,?_,fun _ _ => separated S D,
    four_frustrated H A S D, triple_frustrated_with_full H A S D, shared_column_divisor A S,?_⟩
  · intro j all
    have I (i) : part (a i) (M j i) = ((p i:ℕ):G) := by
      rw [all i,←Int.cast_natCast,←A.norm,normZ_eq,Zsqrtd.norm_eq_mul_conj]; rfl
    have Z := (MagicNumbers.magnitudes_of_fits D S.fits).1 j
    apply Z
    simp only [word,I,←Nat.cast_prod,offset,←Nat.cast_pow,Zsqrtd.im_natCast]
  · by_cases stars : ∃ j i, M j i=1
    · exact Or.inr stars
    · have pure : ∀ j i, M j i≠1 := fun j i h => stars ⟨j,i,h⟩
      exact Or.inl ⟨pure,unit_rank H A S D pure,fun i =>
        ⟨all_coprime_prime_lower_bound (H.prime i) (H.dvd i) P Q ((all_unit_iff H A S).mp pure),
          lt_of_not_ge (fun large => (large_forces_star H A S D i large).elim (fun j h => pure j i h))⟩⟩

theorem support_four {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (pq : p≠q) (pr : p≠r) (ps : p≠s) (qr : q≠r) (qs : q≠s) (rs : r≠s) :
    Support (p*q*r*s) ![p,q,r,s] := by
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j eq; fin_cases i <;> fin_cases j <;> simp_all
  · simp [Fin.prod_univ_four]

/-- A size-and-residue exclusion on a genuine square, with p in any position
among the four distinct primes. -/
theorem excluded_five_mod_eight {g : Fin 3 → Fin 3 → ℤ} {t : ℤ} (lines : Lines g t)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (pq : p≠q) (pr : p≠r) (ps : p≠s) (qr : q≠r) (qs : q≠s) (rs : r≠s)
    (res : p%8=5) (large : 2*(q*r*s)^2≤p^2) : g 1 1≠((p*q*r*s:ℕ):ℤ)^2 := by
  intro center
  have H := support_four hp hq hr hs pq pr ps qr qs rs
  have bound : p^4 < 2*(p*q*r*s)^2 := five_mod_eight_bound lines prim distinct sq center H 0 res
  have ge := Nat.mul_le_mul_left (p^2) large
  nlinarith only [bound,ge]

#print axioms triple_frustrated_with_full
#print axioms shared_column_divisor
#print axioms square_signature
#print axioms excluded_five_mod_eight
end ThreePrimeResidual.Physical.Binary.FourPrime
