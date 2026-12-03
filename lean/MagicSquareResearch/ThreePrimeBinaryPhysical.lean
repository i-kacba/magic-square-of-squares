import MagicSquareResearch.ThreePrimePhysicalSquare
import MagicSquareResearch.ThreePrimeMagicNumbersPhysical
import MagicSquareResearch.ThreePrimeLayoutContent
import MagicSquareResearch.GlobalQuartetGrid

/-! Block-generic binary words for the balanced/extreme branch. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

abbrev Digit := Fin 3
abbrev Vector := Fin 3 → Digit
abbrev Matrix3 := Fin 4 → Vector

def complement (d : Digit) : Digit := ![2,1,0] d
def side (s : Bool) (z : G) : G := if s then z else star z
def part (z : G) (d : Digit) : G := ![(star z)^2,z*star z,z^2] d
def value (A : Fin 3 → G) (v : Vector) : G :=
  part (A 0) (v 0)*part (A 1) (v 1)*part (A 2) (v 2)

def binaryMatrix (M : Rows) : Matrix3 := fun j =>
  ![if M.P j=2 then 1 else 0,M.Q j,M.R j]

theorem real_word {M : Rows} (H : BalancedExtreme M) (a b c : G) (j : Fin 4) :
    value ![a^2,b,c] (binaryMatrix M j)=M.col a b c j := by
  have K := H j
  have row : ∀ (i : Digit), i ≠ 1 →
      part (a^2) (if i=2 then 1 else 0)=block a 4 i := by
    intro i h
    fin_cases i <;> first | contradiction | simp [part,block,star_pow] <;> ring
  have lower (z : G) (i : Digit) : part z i=block z 2 i := by
    fin_cases i <;> simp [part,block]
  change part (a^2) (if M.P j=2 then 1 else 0) * part b (M.Q j) * part c (M.R j) = _
  rw [row _ K,lower,lower]
  rfl

theorem flip_value (A : Fin 3 → G) (v : Vector) :
    value A (fun i => complement (v i))=star (value A v) := by
  have h (z : G) (d : Digit) : part z (complement d)=star (part z d) := by
    fin_cases d <;> simp [part,complement,star_mul,star_pow]
  simp only [value,h,star_mul]
  ac_rfl

theorem part_norm (z : G) (d : Digit) : normZ (part z d)=(normZ z)^2 := by
  fin_cases d <;> simp [part,normZ_mul,normZ_star,pow_two]

def total (A : Fin 3 → G) : ℤ := normZ (A 0)*normZ (A 1)*normZ (A 2)
theorem value_norm (A : Fin 3 → G) (v : Vector) : normZ (value A v)=(total A)^2 := by
  simp only [total,value,normZ_mul,part_norm,mul_pow]

structure Blocks (A : Fin 3 → G) : Prop where
  primitive : ∀ i, EFEComposite.Primitive (A i)
  odd : ∀ i, Odd (normZ (A i))
  big : ∀ i, 1 < normZ (A i)
  cop : ∀ i j, i ≠ j → (normZ (A i)).natAbs.Coprime (normZ (A j)).natAbs

theorem actual_blocks {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (ha : normZ a=p) (hb : normZ b=q) (hc : normZ c=r) :
    Blocks ![a^2,b,c] := by
  have odd {s : ℕ} (h : s%2=1) : Odd (s:ℤ) := by exact_mod_cast Nat.odd_iff.mpr h
  have Pa : 1<(p:ℤ) := by exact_mod_cast hp.one_lt
  have Qb : 1<(q:ℤ) := by exact_mod_cast hq.one_lt
  have Rc : 1<(r:ℤ) := by exact_mod_cast hr.one_lt
  have PQ := ((Nat.coprime_primes hp hq).mpr pq).pow_left 2
  have PR := ((Nat.coprime_primes hp hr).mpr pr).pow_left 2
  have QR := (Nat.coprime_primes hq hr).mpr qr
  constructor
  · intro i
    fin_cases i
    · exact FullPrime.primitive_gaussian_power hp po ha 2
    · simpa using FullPrime.primitive_gaussian_power hq qo hb 1
    · simpa using FullPrime.primitive_gaussian_power hr ro hc 1
  · intro i
    fin_cases i <;> simp [normZ_pow,ha,hb,hc] <;> first | exact (odd po).pow | exact odd po | exact odd qo | exact odd ro | exact Nat.odd_iff.mpr po | exact Nat.odd_iff.mpr qo | exact Nat.odd_iff.mpr ro
  · intro i
    fin_cases i <;> simp_all [normZ_pow,one_lt_pow₀]
  · intro i j h
    have QP := PQ.symm
    have RP := PR.symm
    have RQ := QR.symm
    fin_cases i <;> fin_cases j <;> simp_all [normZ_pow,Int.natAbs_pow] <;> assumption

theorem side_norm (s : Bool) (z : G) : normZ (side s z)=normZ z := by
  cases s <;> simp [side,normZ_star]

theorem side_primitive {z : G} (h : EFEComposite.Primitive z) (s : Bool) :
    EFEComposite.Primitive (side s z) := by
  cases s <;> simpa [side,EFEComposite.Primitive,Zsqrtd.re_star,Zsqrtd.im_star] using h

/-- A product of independently selected one-sided powers is primitive. -/
theorem primitive_product {A : Fin 3 → G} (B : Blocks A) (s : Fin 3 → Bool) (n : Fin 3 → ℕ) :
    EFEComposite.Primitive ((side (s 0) (A 0))^(n 0)*(side (s 1) (A 1))^(n 1)*
      (side (s 2) (A 2))^(n 2)) := by
  have P i := EFEComposite.primitive_pow (side_primitive (B.primitive i) (s i))
    (by rw [side_norm]; exact B.odd i) (n i)
  have C i j (ne : i≠j) := ((B.cop i j ne).pow_left (n i)).pow_right (n j)
  apply EFEComposite.primitive_mul (EFEComposite.primitive_mul (P 0) (P 1) ?_) (P 2)
  · simpa [normZ_mul,normZ_pow,side_norm,Int.natAbs_mul,Int.natAbs_pow] using (C 0 2 (by decide)).mul_left (C 1 2 (by decide))
  · simpa [normZ_pow,side_norm,Int.natAbs_pow] using C 0 1 (by decide)

theorem extreme_primitive {A : Fin 3 → G} (B : Blocks A) {v : Vector} (h : ∀ i, v i≠1) :
    EFEComposite.Primitive (value A v) := by
  have L (z : G) (d : Digit) (ne : d≠1) : part z d=(side (decide (d=2)) z)^2 := by
    fin_cases d <;> simp_all [part,side]
  simpa only [value,L _ _ (h 0),L _ _ (h 1),L _ _ (h 2)] using
    primitive_product B (fun i => decide (v i=2)) (fun _ => 2)

private theorem unit_offset {w : G} {s : ℕ} (hs : s.Prime) (prim : EFEComposite.Primitive w)
    (odd : Odd (normZ w)) (div : (s:ℤ)∣normZ w) : ¬(s:ℤ)∣offset w := by
  intro hi
  have D : (s:ℤ)∣normZ (w^2) := by rw [normZ_pow]; exact div.trans (dvd_pow_self _ (by decide))
  have pi := Nat.prime_iff_prime_int.mp hs
  have re : (s:ℤ) ∣ (w^2).re := by
    apply pi.dvd_of_dvd_pow (n:=2)
    change (s:ℤ)∣(w^2).im at hi
    have H := dvd_sub D (hi.trans (dvd_pow_self _ (by decide : 2≠0)))
    simpa [normZ] using H
  have C := EFEComposite.primitive_pow prim odd 2
  exact hs.not_dvd_one (C.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp re) (Int.natCast_dvd.mp hi))

/-- The small-support exception forces an actual star in every binary
realization of the primitive grid, regardless of the ordering of its primes. -/
theorem has_star {e p q r : ℕ} (he : e=p^2*q*r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} {M : Rows} (ha : normZ a=p) (hb : normZ b=q) (hc : normZ c=r)
    (B : Blocks ![a^2,b,c]) (matchD : Matches M a b c x y) (binary : BalancedExtreme M) :
    ∃ j i, binaryMatrix M j i=1 := by
  have ep : 0<e := by rw [he]; exact mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) hr.pos
  have subset : e.primeFactors ⊆ {p,q,r} := by
    intro s h
    obtain ⟨hs,d,_⟩ := Nat.mem_primeFactors.mp h
    rw [he] at d
    rcases hs.dvd_mul.mp d with h|h
    · rcases hs.dvd_mul.mp h with h|h
      · simp [(Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow h)]
      · simp [(Nat.prime_dvd_prime_iff_eq hs hq).mp h]
    · simp [(Nat.prime_dvd_prime_iff_eq hs hr).mp h]
  have small := (Finset.card_le_card subset).trans (show ({p,q,r}:Finset ℕ).card≤3 by
    calc _ ≤ ({q,r}:Finset ℕ).card+1 := Finset.card_insert_le ..
         _ ≤ (({r}:Finset ℕ).card+1)+1 := by gcongr; exact Finset.card_insert_le ..
         _ = 3 := by simp)
  obtain ⟨s,sm,j,d,_⟩ := GlobalQuartet.primitive_small_support_exception ep distinct sq prim small
  by_contra! h
  let W := value ![a^2,b,c] (binaryMatrix M j)
  have N : normZ W=(e:ℤ)^2 := by
    dsimp only [W]
    rw [value_norm,he]
    simp [total,normZ_pow,ha,hb,hc]
  have odd : Odd (normZ W) := by
    rw [show normZ W=(total ![a^2,b,c])^2 from value_norm ..]
    exact (((B.odd 0).mul (B.odd 1)).mul (B.odd 2)).pow
  obtain ⟨hs,se,_⟩ := Nat.mem_primeFactors.mp sm
  have H := unit_offset hs (extreme_primitive B (h j)) odd (by
    rw [N]
    exact (Int.natCast_dvd_natCast.mpr se).trans (dvd_pow_self _ (by decide : 2≠0)))
  have eq := (matchD j).trans (congrArg (fun z => |offset z|) (real_word binary a b c j).symm)
  rcases abs_eq_abs.mp eq with K|K <;> rw [K] at d
  · exact H d
  · exact H (dvd_neg.mp d)

#print axioms has_star
end ThreePrimeResidual.Physical.Binary
