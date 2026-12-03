import MagicSquareResearch.Rank5544BridgePairing

/-! Some singular fibers of the pencil only affect a tangent paired with a square. -/
namespace MagicSquareRank5544
open MagicSquareCorner5544

theorem primitive_pair {p : ℕ} (hp : p.Prime) {t w : ℤ} (cp : IsCoprime w t) :
    (t:ZMod p) ≠ 0 ∨ (w:ZMod p) ≠ 0 := by
  by_contra! h
  have unit := cp.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1)
  have dvd := isUnit_iff_dvd_one.mp unit
  exact hp.not_dvd_one (by exact_mod_cast dvd)

private theorem eq_all {r : Bool} {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations (triple r) (t^2) z) (i j : Fin 3) :
    triple r i*z i^2 + roots i*t^2 = triple r j*z j^2 + roots j*t^2 := by
  obtain ⟨h0,h1,h2⟩ := h
  have cases3 : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide +kernel
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> linarith only [h0,h1,h2]

theorem project_conic {r : Bool} {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations (triple r) (t^2) z) (i : Fin 3) :
    quad (coeff r i) (projection t z i)=0 := by
  have eq := eq_all h (i+1) (i+2)
  change (roots (i+1)-roots (i+2))*t^2+triple r (i+1)*z (i+1)^2+
    (-triple r (i+2))*z (i+2)^2=0
  linear_combination eq

theorem project_primitive {p : ℕ} (hp : p.Prime) {r : Bool} {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations (triple r) (t^2) z) (cp : IsCoprime (z 0) t)
    (hu : (triple r 0:ZMod p) ≠ 0) (i : Fin 3) : PrimitiveAt p (projection t z i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases ht : (t:ZMod p) ≠ 0
  · exact ⟨0,ht⟩
  have hz := (primitive_pair hp cp).resolve_left ht
  have tz := not_ne_iff.mp ht
  refine ⟨1,?_⟩
  change (z (i+1):ZMod p) ≠ 0
  intro ez
  have eq := congrArg (fun n : ℤ => (n:ZMod p)) (eq_all h 0 (i+1))
  push_cast at eq
  simp [tz,ez,hu,hz] at eq

def squareUnitTest (p : ℕ) (k : ℤ) := vp p k = 0 ∧
  (unitPart p k % (p:ℤ))^((p-1)/2) % (p:ℤ) = 1

instance (p : ℕ) (k : ℤ) : Decidable (squareUnitTest p k) := by
  unfold squareUnitTest
  infer_instance

theorem squareUnitSymbol {p : ℕ} (odd : p ≠ 2) {k : ℤ} (hk : squareUnitTest p k) (v : ℤ) :
    hilbertFormula p v k = 1 := by
  obtain ⟨hv,hr⟩ := hk
  simp only [hilbertFormula,if_neg odd,hv,hr,if_true,pow_zero,one_pow,mul_zero,
    zero_mul,Nat.cast_zero,mul_one]
  rfl

def mixedPlaces (r : Bool) : List ℕ := bad.filter fun p =>
  decide (p ≠ 2 ∧ (triple r 0:ZMod p) ≠ 0 ∧ ∀ i, squareUnitTest p (triple (!r) i) ∨
    ((triple (!r) i:ZMod p) ≠ 0 ∧ (∀ j, (coeff r i j:ZMod p) ≠ 0) ∧
    ∃ j, (points r i j:ZMod p) ≠ 0))

theorem local_sign_mixed {p : ℕ} {r : Bool} (mem : p ∈ mixedPlaces r)
    {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations (triple r) (t^2) z)
    (tn : t ≠ 0) (cp : IsCoprime (z 0) t) : localProduct r p t z = 1 := by
  have ⟨hb,hh⟩ := List.mem_filter.mp mem
  have hp := (by decide +kernel : ∀ q ∈ bad, Nat.Prime q) p hb
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨odd,hu,rest⟩ := of_decide_eq_true hh
  have two : (2:ZMod p) ≠ 0 := by
    intro ez
    have div : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ez)
    exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp div)
  unfold localProduct
  apply Finset.prod_eq_one
  intro i _
  rcases rest i with sq | ⟨pk,pj,pt⟩
  · exact squareUnitSymbol odd sq _
  apply hilbert_even_unit odd _ pk
  exact conic_even two pj ((by decide +kernel : ∀ r i, quad (coeff r i) (points r i)=0) r i)
    (project_conic h i) pt (project_primitive hp h cp hu i) (tangent_nonzero tn h i)

#print axioms local_sign_mixed

end MagicSquareRank5544

