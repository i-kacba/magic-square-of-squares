import MagicSquareResearch.EdgeMinimalFirstBitQuotients
import MagicSquareResearch.EdgeLinearFactorTransferBlocks

/-! The exact linear sign depends on the second endpoint bit and the
signed quartic branch, even when the common divisor spans both classes. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual

private theorem eval_norm {p : ℕ} (E : G →+* ZMod p) (w : G) :
    E w * E (star w) = (normZ w : ZMod p) := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, ← normZ_eq, map_intCast]

private theorem eval_unit {p : ℕ} (E : G →+* ZMod p) {w : G}
    (h : (normZ w : ZMod p) ≠ 0) : E w ≠ 0 := by
  intro z
  exact h (by rw [← eval_norm E, z, zero_mul])

private theorem eval_i_ne {p : ℕ} [Fact p.Prime] (E : G →+* ZMod p) :
    E gaussianI ≠ 0 := by
  intro z
  have H := congrArg E gaussianI_sq
  simp [z] at H

private theorem complement {p : ℕ} [Fact p.Prime] (E : G →+* ZMod p)
    (w : G) (two : (2 : ZMod p) ≠ 0) (n : (normZ w : ZMod p) = 0)
    (o : (offset w : ZMod p) ≠ 0) : E (star w) ≠ 0 ↔ E w = 0 := by
  rw [← eval_norm E] at n
  refine ⟨fun h => (mul_eq_zero.mp n).resolve_right h, ?_⟩
  intro z zs
  have C : (⟨0,2⟩ : G) = 2*gaussianI := by ext <;> norm_num [gaussianI]
  have D := diff_eq E w
  rw [diff, z, zs, C, map_mul, map_ofNat] at D
  have H := (mul_eq_zero.mp (show (2 : ZMod p)*E gaussianI*(offset w : ZMod p)=0 by
    simpa using D.symm)).resolve_left (mul_ne_zero two (eval_i_ne E))
  exact o H

private theorem surviving_component {f e : ℕ} (he : 0 < e) (fe : f ∣ e)
    (i : f.primeFactors) [Fact (Nat.Prime (i : ℕ))]
    (w u : Fin 4 → G) (π : e.primeFactors → G)
    (idx : e.primeFactors → Fin 4 → ℕ)
    (pn : ∀ l, normZ (π l) = (l : ℕ))
    (words : ∀ j, (u j).norm.natAbs = 1 ∧
      w j = u j * columnWords π (fun l => e.factorization l) idx j)
    (odd : (i : ℕ) % 2 = 1) (two : (2 : ZMod (i : ℕ)) ≠ 0)
    (n : ∀ j, (normZ (w j) : ZMod (i : ℕ)) = 0)
    (o0 : (offset (w 0) : ZMod (i : ℕ)) ≠ 0)
    (o3 : (offset (w 3) : ZMod (i : ℕ)) ≠ 0) :
    ∃ E : G →+* ZMod (i : ℕ), E (w 0) ≠ 0 ∧
      E (orientedRoot (endpointClass he fe idx 3 i).2 (w 3)) ≠ 0 := by
  classical
  let l := liftPrime he fe i
  have pp := (Nat.mem_primeFactors.mp i.property).1
  let _ : Fact (Nat.Prime (l : ℕ)) := ⟨pp⟩
  obtain ⟨E, kill, survive⟩ := exists_split_eval pp odd (pn l)
  have Z (j : Fin 4) : E (w j) = 0 ↔ idx l j ≠ 0 :=
    component_zero_iff_nonzero_index l π pn idx j (words j).1 (words j).2 E kill survive
  have C0 := complement E (w 0) two (n 0) o0
  have C3 := complement E (w 3) two (n 3) o3
  have I := eval_i_ne E
  have si : star gaussianI = -gaussianI := by ext <;> simp [gaussianI]
  change ∃ E' : G →+* ZMod (i : ℕ), E' (w 0) ≠ 0 ∧
    E' (orientedRoot (decide (decide (idx l 0=0) = decide (idx l 3=0))) (w 3)) ≠ 0
  by_cases a : idx l 0 = 0
  · have nz0 : E (w 0) ≠ 0 := fun h => (Z 0).mp h a
    refine ⟨E,nz0,?_⟩
    by_cases c : idx l 3 = 0
    · simpa [orientedRoot,a,c] using (show E (w 3) ≠ 0 from fun h => (Z 3).mp h c)
    · simpa [orientedRoot,a,c,map_mul] using mul_ne_zero I (C3.mpr ((Z 3).mpr c))
  · let EC := E.comp (starRingEnd G)
    refine ⟨EC,C0.mpr ((Z 0).mpr a),?_⟩
    change E (star (orientedRoot _ (w 3))) ≠ 0
    by_cases c : idx l 3 = 0
    · have nz3 : E (w 3) ≠ 0 := fun h => (Z 3).mp h c
      simpa [orientedRoot,a,c,star_mul,si,map_mul] using mul_ne_zero nz3 (neg_ne_zero.mpr I)
    · simpa [orientedRoot,a,c] using C3.mpr ((Z 3).mpr c)

/-- A positive branch uses the transverse sign and a negative branch
uses its opposite. -/
def firstBitLinearSign (s : Bool × Bool) (sa sc positive : Bool) : Bool :=
  if positive then transverseSign s sa sc else !transverseSign s sa sc

/-- Switching both the second endpoint bit and the quartic sign preserves
the linear factor being selected. -/
theorem first_bit_linear_sign_flip (b s sa sc positive : Bool) :
    firstBitLinearSign (b,!s) sa sc (!positive) =
      firstBitLinearSign (b,s) sa sc positive := by
  cases s <;> cases sa <;> cases sc <;> cases positive <;> rfl

private theorem transverse_sign_cast {p : ℕ} (s : Bool × Bool) (sa sc : Bool) :
    (signInt (transverseSign s sa sc) : ZMod p) =
      -((signInt sa : ZMod p) * (signInt sc : ZMod p) * (signInt s.2 : ZMod p)) := by
  rcases s with ⟨s₁,s₂⟩
  cases s₂ <;> cases sa <;> cases sc <;> simp [transverseSign,signInt]

private theorem local_sign_cast {p : ℕ} (s : Bool × Bool) (sa sc positive : Bool) :
    (signInt (firstBitLinearSign s sa sc positive) : ZMod p) =
      (signInt (transverseSign s sa sc) : ZMod p) * (signInt positive : ZMod p) := by
  cases positive <;> cases h : transverseSign s sa sc <;> simp [firstBitLinearSign,h,signInt]

theorem signed_edge_product_nonzero {p : ℕ} [Fact p.Prime] (sa : Bool) (w : Fin 4 → G)
    (n0 : (normZ (w 3) : ZMod p) = 0) (o3 : (offset (w 3) : ZMod p) ≠ 0) :
    ((signInt sa*edgeProduct w : ℤ) : ZMod p) ≠ 0 := by
  obtain ⟨P,Q⟩ := word_square_roots (w 3)
  have ph : (plusRoot (w 3) : ZMod p)^2 = (offset (w 3) : ZMod p) := by
    simpa [n0] using congrArg (fun z : ℤ => (z : ZMod p)) P
  have qh : (minusRoot (w 3) : ZMod p)^2 = -(offset (w 3) : ZMod p) := by
    simpa [n0] using congrArg (fun z : ℤ => (z : ZMod p)) Q
  have pa : (plusRoot (w 3) : ZMod p) ≠ 0 := fun z => o3 (by simpa [z] using ph.symm)
  have qa : (minusRoot (w 3) : ZMod p) ≠ 0 := fun z => o3 (by simpa [z] using qh)
  have sa0 : (signInt sa : ZMod p) ≠ 0 := by cases sa <;> simp [signInt]
  push_cast [edgeProduct]
  exact mul_ne_zero sa0 (mul_ne_zero pa qa)

/-- At one cofactor prime, the original signed products select the linear
factor after removing any common divisor of the two oriented corners. -/
theorem first_bit_local_factor {f e : ℕ} (he : 0 < e) (fe : f ∣ e)
    {a b : ℤ} (edge : a+b=24*(f:ℤ)^2)
    (i : f.primeFactors) (large : 17 ≤ (i : ℕ))
    (w u : Fin 4 → G) (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (wn : ∀ j, normZ (w j)=(e:ℤ)^2) (wo : ∀ j, offset (w j)=directions a b j)
    (words : ∀ j, (u j).norm.natAbs=1 ∧
      w j=u j*columnWords π (fun l => e.factorization l) idx j)
    (pn : ∀ l, normZ (π l)=(l:ℕ))
    (sa sc positive : Bool) {g x y : G}
    (hx : w 0=g*x) (hy : orientedRoot (endpointClass he fe idx 3 i).1 (w 1)=g*y)
    (eqn : normZ x=normZ y)
    (ny : (normZ y : ZMod (i : ℕ)) ≠ 0)
    (o0 : (offset (w 0) : ZMod (i : ℕ)) ≠ 0)
    (o3 : (offset (w 3) : ZMod (i : ℕ)) ≠ 0)
    (branch : ((signInt sc*plusCorners w : ℤ) : ZMod (i : ℕ)) =
      (signInt positive : ZMod (i : ℕ)) * ((signInt sa*edgeProduct w : ℤ) : ZMod (i : ℕ))) :
    ∃ E : G →+* ZMod (i : ℕ),
      (2 : ZMod (i : ℕ)) ≠ 0 ∧ (normZ y : ZMod (i : ℕ)) ≠ 0 ∧
      E x = (signInt (firstBitLinearSign (endpointClass he fe idx 3 i) sa sc positive) :
        ZMod (i : ℕ)) * E gaussianI * E y := by
  let p : ℕ := i
  let s := endpointClass he fe idx 3 i
  obtain ⟨pp,pf,_⟩ := Nat.mem_primeFactors.mp i.property
  let _ : Fact p.Prime := ⟨pp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro z
    have H := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp z)
    omega
  have odd : p % 2 = 1 := pp.eq_two_or_odd.resolve_left (by omega)
  have w0 (j : Fin 4) : (normZ (w j) : ZMod p) = 0 := by
    rw [wn,Int.cast_pow,Int.cast_natCast,(ZMod.natCast_eq_zero_iff e p).mpr (pf.trans fe),
      zero_pow (by decide)]
  obtain ⟨E,E0,E3⟩ := surviving_component he fe i w u π idx pn words odd two w0 o0 o3
  have eg : E g ≠ 0 := fun z => E0 (by rw [hx,map_mul,z,zero_mul])
  have emod : (a : ZMod p) + (b : ZMod p) = 0 := by
    have H := congrArg (fun z : ℤ => (z : ZMod p)) edge
    push_cast at H
    simpa [(ZMod.natCast_eq_zero_iff f p).mpr pf] using H
  have d1 : (offset (w 1) : ZMod p) = -(offset (w 0) : ZMod p) := by
    rw [wo,wo]
    exact eq_neg_of_add_eq_zero_right emod
  have d3 : (offset (w 3) : ZMod p) = 2*(offset (w 0) : ZMod p) := by
    rw [wo,wo]
    change ((a-b:ℤ) : ZMod p)=2*(a : ZMod p)
    push_cast
    linear_combination -emod
  have AZ := signed_edge_product_nonzero sa w (w0 3) o3
  have H := signed_linear_factor_ratio E w s sa sc hx hy eg
    (eval_unit E (by rwa [eqn])) (eval_unit E ny) w0 E3 d3 d1
  dsimp only at H
  rw [← transverse_sign_cast,branch] at H
  refine ⟨E,two,ny,mul_right_cancel₀ AZ ?_⟩
  rw [local_sign_cast]
  linear_combination H

#print axioms first_bit_linear_sign_flip
#print axioms signed_edge_product_nonzero
#print axioms first_bit_local_factor

end MagicSquareCenter.EdgeBinaryQuartic
