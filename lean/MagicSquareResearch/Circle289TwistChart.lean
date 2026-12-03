import MagicSquareResearch.Circle289TwistCoordinates
import Mathlib.Data.ZMod.Units

/-! Local square-residue masks on the two primitive charts. -/
namespace MagicSquareCircle289Twist

structure Masks (N : ℕ) where
  plain : ℕ → ℕ
  first : ℕ → ℕ
  second : ℕ → ℕ
  infinity : List (ZMod N)

def possible {N : ℕ} (m : Masks N) (D : ℤ) (k j l : ℕ) : Bool :=
  ((m.plain k &&& m.first j &&& m.second l) != 0) ||
  (decide (k.Coprime N) && m.infinity.any (fun n =>
    (m.plain j).testBit (((k:ZMod N)-64*D*n).val) &&
    (m.plain l).testBit (((k:ZMod N)-289*D*n).val)))

def Covers (N : ℕ) (s : ZMod N) (k mask : ℕ) : Prop :=
  ∀ t : ZMod N, mask.testBit (s+k*t^2).val = true

private theorem unit_int {p e : ℕ} (pp : p.Prime) (ep : 0<e) (z : ℤ) :
    IsUnit (z:ZMod (p^e)) ↔ ¬p ∣ z.natAbs := by
  have H := ZMod.isUnit_natCast_iff_not_dvd_pow (a:=z.natAbs) pp ep
  rw [← Int.cast_natCast,Int.natCast_natAbs] at H
  rcases le_or_gt 0 z with pos|neg
  · simpa only [abs_of_nonneg pos] using H
  · simpa only [abs_of_neg neg,Int.cast_neg,IsUnit.neg_iff] using H

theorem chart_sieve {p e : ℕ} (pp : p.Prime) (ep : 0<e) {D : ℤ} {k j l : ℕ}
    (masks : Masks (p^e)) (row : IntegralRow D k j l)
    (ck : Covers (p^e) 0 k (masks.plain k)) (cj : Covers (p^e) 0 j (masks.plain j))
    (cl : Covers (p^e) 0 l (masks.plain l))
    (ca : Covers (p^e) (64*D) j (masks.first j)) (cb : Covers (p^e) (289*D) l (masks.second l))
    (ci : ∀ t : ZMod (p^e), ¬ t.val.Coprime (p^e) → t^2 ∈ masks.infinity) :
    possible masks D k j l = true := by
  obtain ⟨m,n,Q,R,S,T,cop,hn,hr,hs,ht⟩ := row
  letI : NeZero (p^e) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let Z := ZMod (p^e)
  have he0 : (m:Z)=(k:Z)*(R:Z)^2 := by simpa [Z] using congrArg (fun z : ℤ => (z:Z)) hr
  have he1 : (m:Z)-64*(D:Z)*(Q:Z)^2=(j:Z)*(S:Z)^2 := by
    rw [hn] at hs
    simpa [Z] using congrArg (fun z : ℤ => (z:Z)) hs
  have he2 : (m:Z)-289*(D:Z)*(Q:Z)^2=(l:Z)*(T:Z)^2 := by
    rw [hn] at ht
    simpa [Z] using congrArg (fun z : ℤ => (z:Z)) ht
  have proj (v : Z) :
      (m:Z)*v^2=(k:Z)*((R:Z)*v)^2 ∧
      (m:Z)*v^2-64*(D:Z)*((Q:Z)*v)^2=(j:Z)*((S:Z)*v)^2 ∧
      (m:Z)*v^2-289*(D:Z)*((Q:Z)*v)^2=(l:Z)*((T:Z)*v)^2 := by
    exact ⟨by linear_combination v^2*he0,by linear_combination v^2*he1,by linear_combination v^2*he2⟩
  have inv (z : Z) (hz : IsUnit z) : ∃ t : Z, z*t=1 := by
    obtain ⟨u,rfl⟩ := hz
    exact ⟨↑u⁻¹,by simp⟩
  by_cases uq : IsUnit (Q:Z)
  · obtain ⟨v,hv⟩ := inv Q uq
    obtain ⟨a,b,c⟩ := proj v
    rw [hv,one_pow,mul_one] at b c
    have H0 := ck ((R:Z)*v)
    have H1 := ca ((S:Z)*v)
    have H2 := cb ((T:Z)*v)
    rw [zero_add,←a] at H0
    rw [←b,add_sub_cancel] at H1
    rw [←c,add_sub_cancel] at H2
    have nz : (masks.plain k &&& masks.first j &&& masks.second l) ≠ 0 := by
      intro ez
      have hh := congrArg (fun z : ℕ => z.testBit ((m:Z)*v^2).val) ez
      simp only [Nat.testBit_and,H0,H1,H2,Bool.and_self,Nat.zero_testBit] at hh
      contradiction
    simp [possible,nz]
  · have pq : p ∣ Q.natAbs := by simpa [unit_int pp ep] using uq
    have um : IsUnit (m:Z) := (unit_int pp ep m).mpr (by
      intro pm
      have pn : p ∣ n.natAbs := by rw [hn,Int.natAbs_pow,pow_two]; exact dvd_mul_of_dvd_left pq _
      exact pp.not_dvd_one ((Int.isCoprime_iff_nat_coprime.mp cop).gcd_eq_one ▸ Nat.dvd_gcd pm pn))
    rw [he0] at um
    obtain ⟨uk,ur⟩ := IsUnit.mul_iff.mp um
    obtain ⟨v,hv⟩ := inv R ((IsUnit.mul_iff.mp (by simpa only [pow_two] using ur)).1)
    obtain ⟨a,b,c⟩ := proj v
    rw [hv,one_pow,mul_one] at a
    rw [a] at b c
    have nb : ¬ IsUnit ((Q:Z)*v) := fun H => uq (IsUnit.mul_iff.mp H).1
    have bad : ¬ ((Q:Z)*v).val.Coprime (p^e) := by
      intro cp
      exact nb (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr cp)
    have bitj := cj ((S:Z)*v)
    have bitl := cl ((T:Z)*v)
    rw [zero_add,←b] at bitj
    rw [zero_add,←c] at bitl
    have hmem := ci ((Q:Z)*v) bad
    have cp := (ZMod.isUnit_iff_coprime _ _).mp uk
    apply Bool.or_eq_true_iff.mpr
    right
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    exact ⟨cp,_,hmem,bitj,bitl⟩

/-- Products of subsets of a prime support, without enumerating the interval up to its product. -/
def products : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => products ps ++ (products ps).map (p * ·)

theorem mem_products {ps : List ℕ} (prime : ∀ p ∈ ps, Nat.Prime p) {k : ℕ}
    (h : k ∣ ps.prod) : k ∈ products ps := by
  induction ps generalizing k with
  | nil => simpa [products] using Nat.eq_one_of_dvd_one h
  | cons p ps ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show k ∣ p*ps.prod from h)
    have hmem := ih (fun q hq => prime q (List.mem_cons_of_mem p hq)) hb
    rcases (Nat.dvd_prime (prime p (by simp))).mp ha with rfl|rfl
    · simp [products,hmem]
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨b,hmem,rfl⟩

end MagicSquareCircle289Twist
