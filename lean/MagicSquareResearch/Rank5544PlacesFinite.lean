import MagicSquareResearch.Rank5544PlacesSwitch
import MagicSquareResearch.Rank5544PlacesPrimitive

/-! Primitive residue tests at all ramified places on A and AB. -/
namespace MagicSquareRank5544.Translated
open MagicSquareCorner5544
open MagicSquareRank5544

def admissible (p : ℕ) (t u : ZMod (placeMod p)) : Bool :=
  if p=2 then (t.val%2 != 0 || u.val%2 != 0) else if p=7 then u != 0 else t != 0

def residueSign (ab : Bool) (p : ℕ) (t : ZMod (placeMod p))
    (z : Fin 3 → ZMod (placeMod p)) (i : Fin 3) : ℤ :=
  localEval p (partner i) (C ab i) (U ab i) ![t,z (i+1),z (i+2)]

def expected (ab : Bool) (p : ℕ) : ℤ :=
  if p=5 ∨ (ab=false ∧ (p=2 ∨ p=11)) then -1 else 1

abbrev TestOver (ab : Bool) (p n : ℕ) (ad : ZMod n → ZMod n → Bool)
    (ev : ZMod n → (Fin 3 → ZMod n) → Fin 3 → ℤ) := ∀ t u : ZMod n, ad t u=true →
  ∀ v : ZMod n, (delta ab 0:ZMod n)*u^2=(delta ab 1:ZMod n)*v^2+(root 1:ZMod n)*t^2 →
  ∀ w : ZMod n, (delta ab 0:ZMod n)*u^2=(delta ab 2:ZMod n)*w^2+(root 2:ZMod n)*t^2 →
  ev t ![u,v,w] 0 * ev t ![u,v,w] 1 * ev t ![u,v,w] 2 = expected ab p

abbrev Test (ab : Bool) (p : ℕ) := TestOver ab p (placeMod p) (admissible p) (residueSign ab p)

private theorem actualTest (mul : HilbertMulLeft) (signs : HilbertSigns) {ab p t z}
    (h : Chart ab t z) (hp : p.Prime) (test : Test ab p)
    (ad : admissible p t (z 0)=true) : placeProduct ab p t z = expected ab p := by
  let Z (i : Fin 3) := (z i : ZMod (placeMod p))
  have zr : root 0=0 := by decide
  have eq (j : Fin 3) : (delta ab 0:ZMod (placeMod p))*Z 0^2=
      (delta ab j:ZMod (placeMod p))*Z j^2+(root j:ZMod (placeMod p))*(t:ZMod (placeMod p))^2 := by
    simpa [Z,zr] using congrArg (fun n : ℤ => (n:ZMod (placeMod p))) (h.equal 0 j)
  have hh := test t (Z 0) ad (Z 1) (eq 1) (Z 2) (eq 2)
  have ze : ![Z 0,Z 1,Z 2]=Z := by funext i; fin_cases i <;> rfl
  rw [ze] at hh
  have en : expected ab p≠0 := by unfold expected; split <;> decide
  have non := mul_ne_zero_iff.mp (hh ▸ en : residueSign ab p t Z 0*residueSign ab p t Z 1*residueSign ab p t Z 2≠0)
  have e (i : Fin 3) (nz : residueSign ab p t Z i≠0) :
      hilbertFormula p (L ab t z i) (partner i) = residueSign ab p t Z i := by
    have pe : (fun j => (projection t z i j:ZMod (placeMod p))) =
        (![↑t,Z (i+1),Z (i+2)] : Fin 3 → ZMod (placeMod p)) := by funext j; fin_cases j <;> rfl
    have kn := (by decide +kernel : ∀ i, partner i≠0) i
    have hk : p=2 → vp p (partner i)=0 := by rintro rfl; exact (by decide +kernel : ∀ j, vp 2 (partner j)=0) i
    have ss := localEval_sound mul signs hp kn hk (fixed ab i).1 (conic h i) (tangent_ne h i)
    simp only [pe] at ss
    exact ss nz
  unfold placeProduct
  rw [Fin.prod_univ_three,e 0 (mul_ne_zero_iff.mp non.1).1,e 1 (mul_ne_zero_iff.mp non.1).2,e 2 non.2,hh]

def small : List ℕ := [2,5,7,11]

theorem admissible_actual {ab t z} (h : Chart ab t z) {p : ℕ} (mem : p∈small) :
    admissible p t (z 0)=true := by
  have choices : p=2 ∨ p=5 ∨ p=7 ∨ p=11 := by simpa [small] using mem
  rcases choices with rfl|rfl|rfl|rfl
  · have bit (a : ℤ) : (a:ZMod 2)≠0 → (a:ZMod 16).val%2≠0 := by
      intro ne hz
      apply ne
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      have ev := ZMod.val_intCast (n:=16) a
      change (2:ℤ) ∣ a
      omega
    change (((t:ZMod 16).val%2 != 0) || ((z 0:ZMod 16).val%2 != 0)) = true
    rcases pair_primitive h (by decide : Nat.Prime 2) with ht|hz
    · have hbit := bit _ ht
      simp
      omega
    · have hbit := bit _ hz
      simp
      omega
  · change ((t:ZMod 5) != 0)=true
    simpa using primitive_five h
  · change ((z 0:ZMod 7) != 0)=true
    simpa using primitive_seven h
  · change ((t:ZMod 11) != 0)=true
    simpa using primitive_eleven h

theorem small_of_test (mul : HilbertMulLeft) (signs : HilbertSigns) {ab p t z}
    (h : Chart ab t z) (mem : p∈small) (test : Test ab p) :
    placeProduct ab p t z = expected ab p :=
  actualTest mul signs h ((by decide +kernel : ∀ p∈small,Nat.Prime p) p mem) test (admissible_actual h mem)

#print axioms admissible_actual
#print axioms small_of_test
end MagicSquareRank5544.Translated

