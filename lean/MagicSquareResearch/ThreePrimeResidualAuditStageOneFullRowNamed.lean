import MagicSquareResearch.ThreePrimeResidualAuditStageOneFullRow
import MagicSquareResearch.ThreePrimeResidualAuditStageOneNamedCorner

/-! Full middle rows of the actual catalogue and their stage-one height contradictions. -/
namespace ThreePrimeResidual.Physical

open Audit

private theorem named_norm (name : String) (a b c : G) (j : Fin 4) :
    normZ (namedWord name a b c j)=normZ a^4*normZ b^2*normZ c^2 := by
  have f (z : G) (k : ℕ) {t : ℤ} (lo : -(k:ℤ)≤t) (hi : t≤k) :
      normZ (factor z k t)=(normZ z)^(2*k) := by
    rw [factor,normZ_mul,normZ_pow,normZ_pow,normZ_star,←pow_add]
    congr 1
    omega
  have lower (i : Fin 3) (ne : i≠0) : -1≤namedWeights name i j ∧ namedWeights name i j≤1 := by
    unfold namedWeights
    simp only [if_neg ne]
    split <;> decide
  have P : -2≤namedWeights name 0 j ∧ namedWeights name 0 j≤2 := by
    change (-2:ℤ) ≤ (if j.val=(if name.toList[1]?=some '0' then 0 else 2) then -1 else -2) ∧ _
    by_cases h : j.val=(if name.toList[1]?=some '0' then 0 else 2) <;> simp [namedWeights,h]
  have fa := f a 2 P.1 P.2
  have fb := f b 1 (lower 1 (by decide)).1 (lower 1 (by decide)).2
  have fc := f c 1 (lower 2 (by decide)).1 (lower 2 (by decide)).2
  norm_num at fa fb fc
  rw [namedWord,normZ_mul,normZ_mul,fa,fb,fc]

def FullMiddle (name : String) : Prop :=
  ∀ j : Fin 4, namedWeights name 1 j= -1 ∨ namedWeights name 1 j=1

instance (name : String) : Decidable (FullMiddle name) :=
  inferInstanceAs (Decidable (∀ _j : Fin 4, _))

theorem middle_opposite {name : String} (full : FullMiddle name)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : let w := namedWord name a b c
      Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) :
    (q:ℤ)<(p:ℤ)^2*(r:ℤ) := by
  have hp0 : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have hq0 : 0<(q:ℤ) := by exact_mod_cast hq.pos
  have hr0 : 0<(r:ℤ) := by exact_mod_cast hr.pos
  let W := namedWord name a b c
  let E := (p:ℤ)^4*(q:ℤ)^2*(r:ℤ)^2
  have odd (s : ℕ) (h : s%2=1) : Odd (s:ℤ) := by exact_mod_cast Nat.odd_iff.mpr h
  have eodd : Odd E := ((odd p po).pow.mul (odd q qo).pow).mul (odd r ro).pow
  have norms (j : Fin 4) : normZ (W j)=E := by rw [show W j=namedWord name a b c j from rfl,named_norm,na,nb,nc]
  have nz := fun j => AuditStageOne.named_offset_ne_zero name j hp hq hr pq pr qr po na nb nc
  have divides (j : Fin 4) : b^2 ∣ W j ∨ b^2 ∣ star (W j) := by
    rcases full j with minus|plus
    · right
      refine ⟨star (factor a 2 (namedWeights name 0 j))*star (factor c 1 (namedWeights name 2 j)),?_⟩
      simp [W,namedWord,minus,factor,star_mul,star_pow]
      ring
    · left
      refine ⟨factor a 2 (namedWeights name 0 j)*factor c 1 (namedWeights name 2 j),?_⟩
      simp [W,namedWord,plus,factor]
      ring
  have bound := full_row_dominance hq qo nb (E:=E) (by dsimp [E]; positivity) eodd norms nz layout divides
  have square : (q:ℤ)^2*(q:ℤ)^2 < (q:ℤ)^2*((p:ℤ)^2*(r:ℤ))^2 := by
    dsimp [E] at bound
    nlinarith only [bound]
  exact (sq_lt_sq₀ hq0.le (by positivity)).mp (lt_of_mul_lt_mul_left square (sq_nonneg _))

private theorem norm_three_impossible {a : G} (h : normZ a=3) : False := by
  have s : a.re^2+a.im^2=3 := h
  have small {x y : ℤ} (e : x^2+y^2=3) : |x|≤1 := by
    by_contra! H
    have H' : (2:ℤ)≤|x| := by omega
    nlinarith only [sq_abs x,mul_self_le_mul_self (by decide : (0:ℤ)≤2) H',e,sq_nonneg y]
  have re := abs_le.mp (small s)
  have swap : a.im^2+a.re^2=3 := by linarith only [s]
  have im := abs_le.mp (small swap)
  have hr : a.re= -1 ∨ a.re=0 ∨ a.re=1 := by omega
  have hi : a.im= -1 ∨ a.im=0 ∨ a.im=1 := by omega
  rcases hr with h|h|h <;> rcases hi with e|e|e <;> norm_num [h,e] at s

theorem cfe_heights_incompatible {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (po : p%2=1) {a : G} (na : normZ a=p) (D : (q:ℤ)<(p:ℤ)^2*(r:ℤ))
    (C : (p:ℤ)^16<4*((q:ℤ)^2*(r:ℤ)^2)^2)
    (E : (r:ℤ)^4<2*(p:ℤ)^3) : False := by
  have p0 : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have q0 : 0<(q:ℤ) := by exact_mod_cast hq.pos
  have r0 : 0<(r:ℤ) := by exact_mod_cast hr.pos
  have q4 := pow_lt_pow_left₀ D q0.le (by decide : 4≠0)
  have P : (p:ℤ)^16 < (p:ℤ)^8 * (4*(r:ℤ)^8) := by
    have U := mul_lt_mul_of_pos_right q4 (show 0<4*(r:ℤ)^4 by positivity)
    nlinarith only [C,U]
  have J := lt_of_mul_lt_mul_left
    (show (p:ℤ)^8*(p:ℤ)^8 < (p:ℤ)^8*(4*(r:ℤ)^8) by nlinarith only [P])
    (show 0≤(p:ℤ)^8 by positivity)
  have E' := mul_self_lt_mul_self (show 0≤(r:ℤ)^4 by positivity) E
  have U : (p:ℤ)^6*(p:ℤ)^2 < (p:ℤ)^6*16 := by nlinarith only [J,E']
  have small := lt_of_mul_lt_mul_left U (show 0≤(p:ℤ)^6 by positivity)
  have low := hp.two_le
  have high : p<4 := by
    by_contra! h
    have h' : (4:ℤ)≤p := by exact_mod_cast h
    nlinarith only [small, mul_self_le_mul_self (by decide : (0:ℤ)≤4) h']
  have ep : p=3 := by omega
  exact norm_three_impossible (by simpa [ep] using na)

theorem efc_heights_incompatible {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (D : (q:ℤ)<(p:ℤ)^2*(r:ℤ)) (C : (r:ℤ)^12 < 4*((p:ℤ)^4*(q:ℤ)^2)^2)
    (E : (p:ℤ)^4<2*(r:ℤ)) : False := by
  have p0 : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have q0 : 0<(q:ℤ) := by exact_mod_cast hq.pos
  have r0 : 0<(r:ℤ) := by exact_mod_cast hr.pos
  have q4 := pow_lt_pow_left₀ D q0.le (by decide : 4≠0)
  have U := mul_lt_mul_of_pos_right q4 (show 0<4*(p:ℤ)^8 by positivity)
  have R : (r:ℤ)^4*(r:ℤ)^8 < (r:ℤ)^4*(4*(p:ℤ)^16) := by nlinarith only [C,U]
  have cap := (sq_lt_sq₀ (show 0≤(r:ℤ)^4 by positivity) (show 0≤2*(p:ℤ)^8 by positivity)).mp
    (show ((r:ℤ)^4)^2 < (2*(p:ℤ)^8)^2 by
      have vv := lt_of_mul_lt_mul_left R (show 0≤(r:ℤ)^4 by positivity)
      nlinarith only [vv])
  have ep := pow_lt_pow_left₀ E (show 0≤(p:ℤ)^4 by positivity) (by decide : 4≠0)
  have J : (p:ℤ)^8*(p:ℤ)^8 < (p:ℤ)^8*32 := by nlinarith only [cap,ep]
  have small := lt_of_mul_lt_mul_left J (show 0≤(p:ℤ)^8 by positivity)
  have p2 : (2:ℤ)≤p := by exact_mod_cast hp.two_le
  have large := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) p2 8
  norm_num at large
  omega

#print axioms middle_opposite
#print axioms cfe_heights_incompatible
#print axioms efc_heights_incompatible
end ThreePrimeResidual.Physical
