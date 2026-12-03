import MagicSquareResearch.CircleVariableSplitCounterexample
import MagicSquareResearch.Circle289TwistChart

/-! Exact signed support of the simultaneous quartic conditions at 34225. -/
namespace Circle34225
open MagicSquareCircleVariableSplit
open MagicSquareCircle289Twist (products mem_products)

def Joint (d m n : ℤ) : Prop :=
  IsSquare (d*quartic 4 13 m n) ∧ IsSquare (d*partner 4 13 m n)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private abbrev F := ZMod 5
private theorem prim_mod (p : ℕ) [Fact (Nat.Prime p)] {m n : ℤ} (cp : IsCoprime m n) :
    (m:ZMod p)≠0 ∨ (n:ZMod p)≠0 := by
  obtain ⟨i,j,e⟩ := cp
  have H := congrArg (fun z : ℤ => (z:ZMod p)) e
  push_cast at H
  by_contra! h
  simp [h.1,h.2] at H

private theorem factor5 {k f : ℤ} (kn : ¬(5:ℤ)∣k) (sq : IsSquare ((5*k)*f)) :
    5∣f ∧ ∀ g : ℤ, f=25*g → 5∣g := by
  have p : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  obtain ⟨r,R⟩ := sq.exists_sq
  have d : (5:ℤ)∣r^2 := R ▸ ⟨k*f,by ring⟩
  obtain ⟨q,rfl⟩ := p.dvd_of_dvd_pow d
  have h : k*f=5*q^2 := by linarith only [R]
  refine ⟨(p.dvd_mul.mp (show (5:ℤ)∣k*f from ⟨q^2,h⟩)).resolve_left kn,?_⟩
  rintro g rfl
  have hh : q^2=5*(k*g) := by linarith only [h]
  obtain ⟨s,rfl⟩ := p.dvd_of_dvd_pow (show (5:ℤ)∣q^2 from ⟨_,hh⟩)
  exact (p.dvd_mul.mp (show (5:ℤ)∣k*g from ⟨s^2,by linarith only [hh]⟩)).resolve_left kn

theorem five_unit {d m n : ℤ} (sf : Squarefree d) (cp : IsCoprime m n) (j : Joint d m n) :
    ¬(5:ℤ)∣d := by
  rintro ⟨k,rfl⟩
  have kn : ¬(5:ℤ)∣k := by
    rintro ⟨t,rfl⟩
    exact (by decide : ¬IsUnit (5:ℤ)) (sf 5 ⟨t,by ring⟩)
  let H := m^2+n^2
  have C : quartic 4 13 m n = 52^2*H^2-185^2*(m*n)^2 := by dsimp [quartic,H]; ring
  have D : partner 4 13 m n = 153^2*H^2-370^2*(m*n)^2 := by dsimp [partner,quartic,H]; ring
  obtain ⟨a,A⟩ := factor5 kn j.1
  obtain ⟨_,B⟩ := factor5 kn j.2
  obtain ⟨t,et⟩ := a
  have HC := congrArg (fun z : ℤ => (z:F)) (et.symm.trans C)
  push_cast at HC
  have zero : (H:F)=0 := by
    exact (by decide +kernel : ∀ h t p : F, 5*t=52^2*h^2-185^2*p^2 → h=0) H t
      ((m:F)*n) HC
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd H 5).mp zero
  have da := A (52^2*v^2-37^2*(m*n)^2) (by rw [C,hv]; ring)
  have db := B (153^2*v^2-74^2*(m*n)^2) (by rw [D,hv]; ring)
  have za := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr da
  have zb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr db
  push_cast at za zb
  have hn : (m:F)^2+(n:F)^2=0 := by simpa [H] using zero
  exact (by decide +kernel : ∀ m n v : F, m≠0 ∨ n≠0 →
    m^2+n^2=0 → 52^2*v^2-37^2*(m*n)^2=0 → 153^2*v^2-74^2*(m*n)^2=0 → False)
    m n v (prim_mod 5 cp) hn za zb

theorem thirteen {d m n : ℤ} (cp : IsCoprime m n) (j : Joint d m n) : IsSquare (d:ZMod 13) := by
  have C {f : ℤ} (h : IsSquare f) : IsSquare (f:ZMod 13) := by
    obtain ⟨r,e⟩ := h.exists_sq
    exact (isSquare_iff_exists_sq _).mpr ⟨r,by simpa using congrArg (fun z : ℤ => (z:ZMod 13)) e⟩
  have a : IsSquare ((d:ZMod 13)*quartic 4 13 (m:ZMod 13) n) := by simpa only [quartic,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] using C j.1
  have b : IsSquare ((d:ZMod 13)*partner 4 13 (m:ZMod 13) n) := by simpa only [partner,quartic,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] using C j.2
  exact (by decide +kernel : ∀ d m n : ZMod 13, m≠0 ∨ n≠0 →
    IsSquare (d*quartic 4 13 m n) → IsSquare (d*partner 4 13 m n) → IsSquare d)
    d m n (prim_mod 13 cp) a b

def allowed (d : ℤ) : Prop := d∈[1,-1,257,-257]
instance (d : ℤ) : Decidable (allowed d) := by unfold allowed; infer_instance

theorem signed_classes {d m n : ℤ} (sf : Squarefree d) (cp : IsCoprime m n)
    (dv : d.natAbs∣(support (4:ℤ) 13).natAbs)
    (dy : (d:ZMod 8)=1 ∨ (d:ZMod 8)= -1) (j : Joint d m n) : allowed d := by
  have dv' : d.natAbs ∣ [5,7,37,257].prod := (Int.squarefree_natAbs.mpr sf |>.dvd_pow_iff_dvd
    (by decide : (2:ℕ)≠0)).mp (dv.trans (by decide +kernel))
  have mem := mem_products (by decide +kernel : ∀ p ∈ [5,7,37,257], Nat.Prime p) dv'
  have tab : ∀ k∈products [5,7,37,257], ∀ z ∈ [(k:ℤ),-k],
      ((z:ZMod 8)=1 ∨ (z:ZMod 8)= -1) → ¬(5:ℤ)∣z → IsSquare (z:ZMod 13) → allowed z := by decide +kernel
  have hz : d ∈ [(d.natAbs:ℤ),-(d.natAbs:ℤ)] := by
    rw [Int.natCast_natAbs]
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rcases le_or_gt 0 d with H|H
    · exact Or.inl (abs_of_nonneg H).symm
    · exact Or.inr (by rw [abs_of_neg H,neg_neg])
  exact tab _ mem d hz dy (five_unit sf cp j) (thirteen cp j)

end Circle34225
