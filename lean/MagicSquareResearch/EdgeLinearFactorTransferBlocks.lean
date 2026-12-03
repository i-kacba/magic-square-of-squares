import MagicSquareResearch.EdgeLinearFactorTransfer
import MagicSquareResearch.EdgeSingleCover

/-! Full-depth allocation of the two quartic factors in one physical class. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open MagicSquares.Witness.SmoothEdge MagicSquares.Witness.EdgeSieve

private theorem complementary_eval {p : ℕ} [Fact p.Prime] (E : G →+* ZMod p)
    (w : G) (two : (2 : ZMod p) ≠ 0) (n : (normZ w : ZMod p) = 0)
    (off : (offset w : ZMod p) ≠ 0) :
    E (star w) ≠ 0 ↔ E w = 0 := by
  have B : E w * E (star w) = 0 := by
    rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, ← normZ_eq, map_intCast, n]
  refine ⟨fun h => (mul_eq_zero.mp B).resolve_right h, ?_⟩
  intro h hs
  have E2 : E (⟨0, 2⟩ : G) ≠ 0 := by
    have H : (⟨0, 2⟩ : G) = (2 : G) * gaussianI := by ext <;> norm_num [gaussianI]
    rw [H, map_mul, map_ofNat]
    apply mul_ne_zero two
    intro z
    have ii : (E gaussianI)^2 = -1 := by rw [← map_pow, gaussianI_sq, map_neg, map_one]
    simp [z] at ii
  have D := diff_eq E w
  rw [diff, h, hs] at D
  simp only [zero_pow (by decide : 2 ≠ 0), sub_self] at D
  exact off ((mul_eq_zero.mp D.symm).resolve_left E2)

private theorem surviving_component_of_label {f e : ℕ} (he : 0 < e) (fe : f ∣ e)
    (i : f.primeFactors) [Fact (Nat.Prime (i : ℕ))]
    (s : Bool × Bool) (w u : Fin 4 → G) (π : e.primeFactors → G)
    (idx : e.primeFactors → Fin 4 → ℕ)
    (normπ : ∀ l, normZ (π l) = (l : ℕ))
    (words : ∀ j, (u j).norm.natAbs = 1 ∧
      w j = u j * columnWords π (fun l => e.factorization l) idx j)
    (tag : endpointClass he fe idx 3 i = s)
    (odd : (i : ℕ) % 2 = 1) (two : (2 : ZMod (i : ℕ)) ≠ 0)
    (n : ∀ j, (normZ (w j) : ZMod (i : ℕ)) = 0)
    (o0 : (offset (w 0) : ZMod (i : ℕ)) ≠ 0)
    (o3 : (offset (w 3) : ZMod (i : ℕ)) ≠ 0) :
    ∃ E : G →+* ZMod (i : ℕ), E (w 0) ≠ 0 ∧ E (orientedRoot s.2 (w 3)) ≠ 0 := by
  classical
  let l := liftPrime he fe i
  have hp : (i : ℕ).Prime := (Nat.mem_primeFactors.mp i.property).1
  let _ : Fact (Nat.Prime (l : ℕ)) := ⟨hp⟩
  obtain ⟨E, kill, survive⟩ := exists_split_eval hp odd (normπ l)
  have Z (j : Fin 4) : E (w j) = 0 ↔ idx l j ≠ 0 :=
    component_zero_iff_nonzero_index l π normπ idx j (words j).1 (words j).2 E kill survive
  have C0 := complementary_eval E (w 0) two (n 0) o0
  have C3 := complementary_eval E (w 3) two (n 3) o3
  have I : E gaussianI ≠ 0 := by
    intro z
    have ii : (E gaussianI)^2 = -1 := by rw [← map_pow, gaussianI_sq, map_neg, map_one]
    simp [z] at ii
  have si : star gaussianI = -gaussianI := by ext <;> simp [gaussianI]
  have bit : (decide (decide (idx l 0 = 0) = decide (idx l 3 = 0))) = s.2 :=
    congrArg Prod.snd tag
  have clas : (decide (E (w 0) = 0) == decide (E (w 3) = 0)) = s.2 := by
    simp only [Z]
    by_cases A : idx l 0 = 0 <;> by_cases B : idx l 3 = 0 <;> simpa [A, B] using bit
  by_cases a : E (w 0) = 0
  · let EC : G →+* ZMod (i : ℕ) := E.comp (starRingEnd G)
    refine ⟨EC, C0.mpr a, ?_⟩
    change E (star (orientedRoot s.2 (w 3))) ≠ 0
    by_cases c : E (w 3) = 0
    · have b : s.2 = true := by simpa [a,c] using clas.symm
      simpa only [orientedRoot,b,if_true] using (C3.mpr c : E (star (w 3)) ≠ 0)
    · have b : s.2 = false := by simpa [a,c] using clas.symm
      change E (star (orientedRoot s.2 (w 3))) ≠ 0
      simp only [orientedRoot,b,Bool.false_eq_true,if_false,star_mul,si,star_star,map_mul,map_neg]
      exact mul_ne_zero c (neg_ne_zero.mpr I)
  · refine ⟨E, a, ?_⟩
    by_cases c : E (w 3) = 0
    · have b : s.2 = false := by simpa [a,c] using clas.symm
      simp only [orientedRoot,b,Bool.false_eq_true,if_false,map_mul]
      exact mul_ne_zero I (C3.mpr c)
    · have b : s.2 = true := by simpa [a,c] using clas.symm
      simpa only [orientedRoot,b,if_true] using c

def transverseSign (s : Bool × Bool) (sa sc : Bool) : Bool := !(decide (sa = sc) == s.2)

private theorem transverse_sign_cast {p : ℕ} (s : Bool × Bool) (sa sc : Bool) :
    (signInt (transverseSign s sa sc) : ZMod p) =
      -((signInt sa : ZMod p) * (signInt sc : ZMod p) * (signInt s.2 : ZMod p)) := by
  rcases s with ⟨s₁,s₂⟩
  cases s₂ <;> cases sa <;> cases sc <;> simp [transverseSign,signInt]

private theorem cast_sign_flip {p : ℕ} (b : Bool) :
    (signInt (!b) : ZMod p) = -(signInt b : ZMod p) := by
  cases b <;> simp [signInt]

/-- Every prime power of each constituent of the merged block is assigned
to its own linear factor by a single signed upper lift. The input words
keep their original units. -/
theorem split_merged_linear_factors {f : ℕ} {a b : ℤ} (fp : 0 < f)
    (edge : a+b=24*(f:ℤ)^2) {t v R S U : ℚ}
    (lift : AffineCover upperCover (1309,85,385) (((a-b:ℤ):ℚ)/(f:ℚ)^2) t v)
    (et : t=1309*R^4) (es : t+51=85*S^4) (eu : t+4851=385*U^4)
    (bs : 2 ∣ S.num.natAbs) (cu : 2 ∣ U.num.natAbs)
    (large : ∀ p : ℕ, p.Prime → p ∣ f → 17 ≤ p) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (w u : Fin 4 → G) (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
      (s : Bool × Bool) (sa sb sc : Bool) {g x y : G},
      (∀ j, normZ (w j)=(e:ℤ)^2) →
      (∀ j, offset (w j)=directions a b j) →
      (∀ j, (u j).norm.natAbs=1 ∧ w j=u j*columnWords π (fun l => e.factorization l) idx j) →
      (∀ l, normZ (π l)=(l:ℕ)) →
      signedA t v = ((signInt sa*edgeProduct w : ℤ):ℚ)/(f:ℚ)^2 →
      signedB t v = ((signInt sb*minusCorners w : ℤ):ℚ)/(f:ℚ)^2 →
      signedC t v = ((signInt sc*plusCorners w : ℤ):ℚ)/(f:ℚ)^2 →
      w 0 = g*x → orientedRoot s.1 (w 1) = g*y → normZ x=normZ y →
      let F := signBlock (endpointClass he fe idx 3) s
      let m := R.den*R.num.natAbs
      let n := (S.num.natAbs/2)*(U.num.natAbs/2)
      let L := linearFactor (transverseSign s sa sc) x y
      let L' := linearFactor (!(transverseSign s sa sc)) x y
      (∀ p : ℕ, p.Prime → p ∣ F → (normZ y : ZMod p) ≠ 0 ∧
        (offset (w 0) : ZMod p) ≠ 0 ∧ (offset (w 3) : ZMod p) ≠ 0) →
      ((F^2 : ℕ) : G) ∣ x^2+y^2 →
      (F=m → ((R.den^2 : ℕ):G) ∣ L ∧ ((R.num.natAbs^2 : ℕ):G) ∣ L') ∧
      (F=n → (((S.num.natAbs/2)^2 : ℕ):G) ∣ L ∧ (((U.num.natAbs/2)^2 : ℕ):G) ∣ L') := by
  classical
  intro e he fe w u π idx s sa sb sc g x y wn wo words pn ea eb ec hx hy eqn F m n L L' units sum
  let label := endpointClass he fe idx 3
  let bit := transverseSign s sa sc
  let D := R.den
  let A := R.num.natAbs
  let B := S.num.natAbs/2
  let C := U.num.natAbs/2
  have v0 : v ≠ 0 := by
    intro zv
    have ht := lift.1
    have pos : 0 < t*(t+51)*(t+4851) := by positivity
    exact pos.ne' (by simpa [zv] using lift.2.2.1.symm)
  have Ff : F ∣ f := by
    change signBlock label s ∣ f
    exact (Finset.dvd_prod_of_mem (signBlock label) (Finset.mem_univ s)).trans
      (dvd_of_eq (sign_block_product fp label))
  have perPrime (p : ℕ) (pp : p.Prime) (pF : p ∣ F) :
      ∃ E : G →+* ZMod p,
        (2 : ZMod p) ≠ 0 ∧ (normZ y : ZMod p) ≠ 0 ∧
        ((p ∣ D ∨ p ∣ B) → E x = (signInt bit : ZMod p) * E gaussianI * E y) ∧
        ((p ∣ A ∨ p ∣ C) → E x = (signInt (!bit) : ZMod p) * E gaussianI * E y) := by
    let _ : Fact p.Prime := ⟨pp⟩
    have pf := pF.trans Ff
    have pl := large p pp pf
    have two : (2 : ZMod p) ≠ 0 := by
      intro q
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp q)
      omega
    have podd : p % 2 = 1 := by
      have h := pp.eq_two_or_odd
      rcases h with q|q
      · omega
      · omega
    obtain ⟨ny, o0, o3⟩ := units p pp pF
    obtain ⟨i, ip, tag⟩ := (prime_dvd_sign_block fp pp label s).mp pF
    have wi (j : Fin 4) : (normZ (w j) : ZMod p) = 0 := by
      rw [wn,Int.cast_pow,Int.cast_natCast,(ZMod.natCast_eq_zero_iff e p).mpr (pf.trans fe),
        zero_pow (by decide)]
    obtain ⟨E, E0, E3⟩ : ∃ E : G →+* ZMod p, E (w 0) ≠ 0 ∧
        E (orientedRoot s.2 (w 3)) ≠ 0 := by
      subst p
      let _ : Fact (Nat.Prime (i : ℕ)) := ⟨pp⟩
      exact surviving_component_of_label he fe i s w u π idx pn words tag podd two wi o0 o3
    have eg : E g ≠ 0 := by
      intro z
      exact E0 (by rw [hx, map_mul, z, zero_mul])
    have unit {w : G} (h : (normZ w : ZMod p) ≠ 0) : E w ≠ 0 := by
      intro z
      have V : E w * E (star w) = (normZ w : ZMod p) := by
        rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, ← normZ_eq, map_intCast]
      exact h (by simpa [z] using V.symm)
    have Eedge : (a : ZMod p) + (b : ZMod p) = 0 := by
      have H := congrArg (fun z : ℤ => (z : ZMod p)) edge
      push_cast at H
      rw [(ZMod.natCast_eq_zero_iff f p).mpr pf, zero_pow (by decide), mul_zero] at H
      exact H
    have d1 : (offset (w 1) : ZMod p) = -(offset (w 0) : ZMod p) := by
      rw [wo, wo]
      change (b : ZMod p) = -(a : ZMod p)
      linear_combination Eedge
    have d3 : (offset (w 3) : ZMod p) = 2*(offset (w 0) : ZMod p) := by
      rw [wo, wo]
      change ((a-b:ℤ) : ZMod p) = 2*(a : ZMod p)
      push_cast
      linear_combination -Eedge
    have AZ : ((signInt sa*edgeProduct w : ℤ):ZMod p) ≠ 0 := by
      obtain ⟨P,Q⟩ := word_square_roots (w 3)
      have ph : (plusRoot (w 3) : ZMod p)^2 = (offset (w 3) : ZMod p) := by
        simpa [wi 3] using congrArg (fun z : ℤ => (z : ZMod p)) P
      have qh : (minusRoot (w 3) : ZMod p)^2 = -(offset (w 3) : ZMod p) := by
        simpa [wi 3] using congrArg (fun z : ℤ => (z : ZMod p)) Q
      have pp' : (plusRoot (w 3) : ZMod p) ≠ 0 := fun z => o3 (by simpa [z] using ph.symm)
      have qq' : (minusRoot (w 3) : ZMod p) ≠ 0 :=
        fun z => o3 (by simpa [z] using qh.symm)
      have sA : (signInt sa : ZMod p) ≠ 0 := by cases sa <;> simp [signInt]
      push_cast [edgeProduct]
      exact mul_ne_zero sA (mul_ne_zero pp' qq')
    obtain ⟨dp, ap, bp, cp, _⟩ := quartic_prime_groups_of_signed_lift pp pl fp pf AZ v0
      lift.2.2.1 lift.2.2.2.1 et es eu ea eb ec
    have H := signed_linear_factor_ratio E w s sa sc hx hy eg
      (unit (by rwa [eqn])) (unit ny) wi E3 d3 d1
    dsimp only at H
    rw [← transverse_sign_cast] at H
    refine ⟨E, two, ny, ?_, ?_⟩
    · intro div
      have same := div.elim (fun d => (dp.mp d).2)
        (fun d => (bp.mp (d.trans (Nat.div_dvd_of_dvd bs))).2)
      rw [same] at H
      exact mul_right_cancel₀ AZ (by simpa only [bit, mul_assoc] using H)
    · intro div
      have opp := div.elim (fun d => (ap.mp d).2)
        (fun d => (cp.mp (d.trans (Nat.div_dvd_of_dvd cu))).2)
      rw [opp] at H
      apply mul_right_cancel₀ AZ
      rw [cast_sign_flip]
      simpa only [bit, mul_neg, neg_mul, mul_assoc] using H
  have complete (J : ℕ) (dJ : J ∣ F) {c : Bool} (pick : ∀ (p : ℕ), p.Prime → p ∣ J →
      ∃ E : G →+* ZMod p, (2 : ZMod p) ≠ 0 ∧ (normZ y : ZMod p) ≠ 0 ∧
        E x = (signInt c : ZMod p) * E gaussianI * E y) :
      ((J^2 : ℕ) : G) ∣ linearFactor c x y := by
    apply rational_dvd_linear_factor c eqn
    · obtain ⟨k, hk⟩ := pow_dvd_pow_of_dvd dJ 2
      have d : ((J^2 : ℕ) : G) ∣ ((F^2 : ℕ) : G) :=
        ⟨(k : G), by exact_mod_cast hk⟩
      exact d.trans sum
    · intro p pp pj
      exact pick p pp (pp.dvd_of_dvd_pow pj)
  have p1 (J : ℕ) (dJ : J ∣ F) (classify : ∀ p : ℕ, p ∣ J → p ∣ D ∨ p ∣ B) :
      ((J^2 : ℕ):G) ∣ L := by
    refine complete J dJ (c:=bit) (fun p pp pj => ?_)
    obtain ⟨E, two, ny, H, _⟩ := perPrime p pp (pj.trans dJ)
    exact ⟨E, two, ny, H (classify p pj)⟩
  have p2 (J : ℕ) (dJ : J ∣ F) (classify : ∀ p : ℕ, p ∣ J → p ∣ A ∨ p ∣ C) :
      ((J^2 : ℕ):G) ∣ L' := by
    refine complete J dJ (c:=!bit) (fun p pp pj => ?_)
    obtain ⟨E, two, ny, _, H⟩ := perPrime p pp (pj.trans dJ)
    exact ⟨E, two, ny, H (classify p pj)⟩
  constructor
  · intro hm
    have d : D ∣ F := hm.symm ▸ dvd_mul_right D A
    have a : A ∣ F := hm.symm ▸ dvd_mul_left A D
    exact ⟨p1 D d (fun _ h => Or.inl h), p2 A a (fun _ h => Or.inl h)⟩
  · intro hn
    have b : B ∣ F := hn.symm ▸ dvd_mul_right B C
    have c : C ∣ F := hn.symm ▸ dvd_mul_left C B
    exact ⟨p1 B b (fun _ h => Or.inr h), p2 C c (fun _ h => Or.inr h)⟩


/-- Convert the assigned divisibilities to the two possible orders of
the plus and minus factors. -/
theorem linear_factor_split_witnesses {p q : ℕ} {x y : G} {b : Bool}
    (dp : ((p^2 : ℕ) : G) ∣ linearFactor b x y)
    (dq : ((q^2 : ℕ) : G) ∣ linearFactor (!b) x y) :
    (∃ U V : G, x+gaussianI*y=((p:ℤ)^2:ℤ)*U ∧ x-gaussianI*y=((q:ℤ)^2:ℤ)*V) ∨
    (∃ U V : G, x+gaussianI*y=((q:ℤ)^2:ℤ)*U ∧ x-gaussianI*y=((p:ℤ)^2:ℤ)*V) := by
  obtain ⟨U, hU⟩ := dp
  obtain ⟨V, hV⟩ := dq
  have P (j : ℕ) : ((j^2 : ℕ) : G) = (((j:ℤ)^2:ℤ):G) := by push_cast; rfl
  rw [P] at hU hV
  cases b
  · left
    refine ⟨U, V, ?_, ?_⟩
    · simpa [linearFactor, signInt] using hU
    · simpa [linearFactor, signInt] using hV
  · right
    refine ⟨V, U, ?_, ?_⟩
    · simpa [linearFactor, signInt] using hV
    · simpa [linearFactor, signInt] using hU

#print axioms split_merged_linear_factors
#print axioms linear_factor_split_witnesses

end MagicSquareCenter.EdgeBinaryQuartic

