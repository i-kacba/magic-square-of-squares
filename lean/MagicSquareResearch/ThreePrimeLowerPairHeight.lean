import MagicSquareResearch.ThreePrimeLayoutContent
import MagicSquareResearch.ThreePrimeResidualAuditReduction

namespace ThreePrimeResidual.Physical

open Audit FullPrime

/-- Two full lower rows agree or disagree uniformly on the retained triple.
The omitted column can have any lower weights. -/
def alignedLower (name : String) (o : Fin 4) (opposite : Bool) : Prop :=
  ∀ i : Fin 3, let j := retained o i
    let s : ℤ := if opposite then -1 else 1
    (namedWeights name 1 j=1 ∧ namedWeights name 2 j=s) ∨
    (namedWeights name 1 j= -1 ∧ namedWeights name 2 j= -s)

instance (name : String) (o : Fin 4) (opposite : Bool) : Decidable (alignedLower name o opposite) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, _))

private theorem aligned_divides {a b c : G} {name : String} {o : Fin 4} {opposite : Bool}
    (h : alignedLower name o opposite) (i : Fin 3) :
    let g := (b*(if opposite then star c else c))^2
    g ∣ namedWord name a b c (retained o i) ∨ g ∣ star (namedWord name a b c (retained o i)) := by
  let j := retained o i
  have H := h i
  cases opposite <;> rcases H with ⟨hb,hc⟩|⟨hb,hc⟩
  case false.inl | true.inl =>
    left
    refine ⟨factor a 2 (namedWeights name 0 j),?_⟩
    simp [namedWord,j,hb,hc,factor] <;> ring
  case false.inr | true.inr =>
    right
    refine ⟨star (factor a 2 (namedWeights name 0 j)),?_⟩
    simp [namedWord,j,hb,hc,factor,star_mul,star_pow] <;> ring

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

/-- Composite-block height inequality for the lower two rows together.
It applies directly to the signed layout, at every height. -/
theorem lower_pair_height {p q r : ℕ} {a b c : G} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    {name : String} {o : Fin 4} {opposite : Bool} (pairs : alignedLower name o opposite)
    (nz : ∀ j, offset (namedWord name a b c j)≠0)
    (layout : let w := namedWord name a b c
              Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) :
    ((q:ℤ)*r)^2 < (if o.val<2 then 2 else 3)*(p:ℤ)^4 := by
  let d := if opposite then star c else c
  have nd : normZ d=r := by cases opposite <;> simp [d,normZ_star,nc]
  have pb : EFEComposite.Primitive b := by simpa using primitive_gaussian_power hq qo nb 1
  have pd : EFEComposite.Primitive d := by simpa using primitive_gaussian_power hr ro nd 1
  have cop : (normZ b).natAbs.Coprime (normZ d).natAbs := by
    simpa [nb,nd] using (Nat.coprime_primes hq hr).mpr qr
  have pp := EFEComposite.primitive_mul pb pd cop
  have nbd : normZ (b*d)=(q:ℤ)*r := by rw [normZ_mul,nb,nd]
  have odd {u : ℕ} (h : u%2=1) : Odd (u:ℤ) := by exact_mod_cast Nat.odd_iff.mpr h
  have oddB : Odd (normZ (b*d)) := nbd ▸ (odd qo).mul (odd ro)
  have hp0 : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have hq0 : 0<(q:ℤ) := by exact_mod_cast hq.pos
  have hr0 : 0<(r:ℤ) := by exact_mod_cast hr.pos
  let E : ℤ := (p:ℤ)^4*q^2*r^2
  have Ns (j : Fin 4) : normZ (namedWord name a b c j)=E := by rw [named_norm,na,nb,nc]
  have h := layout_common_factor (g:=(b*d)^2) (EFEComposite.primitive_pow pp oddB 2)
    (by rw [normZ_pow]; exact oddB.pow) (E:=E) (by dsimp [E]; positivity)
    (((odd po).pow.mul (odd qo).pow).mul (odd ro).pow) Ns nz layout o (aligned_divides pairs)
  rw [normZ_pow,nbd] at h
  have qrpos : 0<((q:ℤ)*r)^2 := by positivity
  apply lt_of_mul_lt_mul_right (a:=((q:ℤ)*r)^2) _ qrpos.le
  dsimp [E] at h
  linear_combination h

#print axioms lower_pair_height
end ThreePrimeResidual.Physical
