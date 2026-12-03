import MagicSquareResearch.EdgeBinaryQuarticTransfer
import MagicSquareResearch.EdgeBinaryQuarticBlockBound
import MagicSquareResearch.EdgePoleFivePrimes

/-! A three-class physical grid merges a full pair of quartic factors. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open MagicSquares.Witness.SmoothEdge MagicSquares.Witness.EdgeSieve

private theorem dvd_block_of_support {f m : ℕ} (fp : 0 < f) (dm : m ∣ f)
    (label : f.primeFactors → Bool × Bool) (t : Bool × Bool)
    (support : ∀ i : f.primeFactors, (i : ℕ) ∣ m → label i = t) :
    m ∣ signBlock label t := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  cases k with
  | zero => simp
  | succ k =>
    have pm := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
    have pd := pm.trans dm
    let i : f.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, pd, fp.ne'⟩⟩
    have I : i ∈ Finset.univ.filter (fun i => label i = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, support i pm⟩
    exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization fp.ne').mp (hpk.trans dm))).trans
      (Finset.dvd_prod_of_mem _ I)

private theorem block_of_bit {f m : ℕ} (fp : 0 < f) (dm : m ∣ f)
    (label : f.primeFactors → Bool × Bool) (b : Bool)
    (unique : ∀ {s t : Bool}, (b,s) ∈ Finset.univ.image label →
      (b,t) ∈ Finset.univ.image label → s=t)
    (support : ∀ i : f.primeFactors, (i : ℕ) ∣ m → (label i).1 = b) :
    ∃ t, m ∣ signBlock label t := by
  by_cases h : ∃ i : f.primeFactors, (i : ℕ) ∣ m
  · obtain ⟨i, di⟩ := h
    refine ⟨label i, dvd_block_of_support fp dm label _ ?_⟩
    intro j dj
    apply Prod.ext ((support j dj).trans (support i di).symm)
    apply unique
    · simpa only [← support j dj] using Finset.mem_image_of_mem label (Finset.mem_univ j)
    · simpa only [← support i di] using Finset.mem_image_of_mem label (Finset.mem_univ i)
  · exact ⟨(b,false), dvd_block_of_support fp dm label _ (fun i d => (h ⟨i,d⟩).elim)⟩

private theorem endpoint_bit {e f : ℕ} (he : 0 < e) (fe : f ∣ e)
    (idx : e.primeFactors → Fin 4 → ℕ) (i : f.primeFactors)
    (ends : ∀ j, j ≠ 2 → idx (liftPrime he fe i) j = 0 ∨
      idx (liftPrime he fe i) j = 2*e.factorization (liftPrime he fe i)) :
    (endpointClass he fe idx 3 i).1 = true ↔ idx (liftPrime he fe i) 0 = idx (liftPrime he fe i) 1 := by
  have pos := BinaryDepthPhase.depth_pos he (liftPrime he fe i)
  rcases ends 0 (by decide) with a|a <;> rcases ends 1 (by decide) with b|b <;>
    simp [endpointClass, signClass, a, b, pos.ne']

private theorem opposite_bit (b c : Bool) (h : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

private theorem signed_bit (b s t : Bool) :
    ((b ≠ true) ↔ s=t) ↔ b = decide (s ≠ t) := by
  cases b <;> cases s <;> cases t <;> decide

set_option maxHeartbeats 600000 in
/-- On one upper lift of the actual oriented primitive grid, one entire
quartic pair divides a single block of the original Gaussian words. -/
theorem three_classes_of_primitive_edge {f : ℕ} {a b : ℤ} (fp : 0 < f)
    (edge : a+b=24*(f : ℤ)^2) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (prim : Primitive (grid ((e : ℤ)^2) a b))
      (inj : (grid ((e : ℤ)^2) a b).Injective2)
      (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
      (w u : Fin 4 → G) (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ j, normZ (w j) = (e : ℤ)^2) →
      (∀ j, offset (w j) = directions a b j) →
      (∀ i, normZ (π i) = (i : ℕ)) → (∀ i j, idx i j ≤ 2*e.factorization i) →
      (∀ j, (u j).norm.natAbs = 1 ∧ w j = u j * columnWords π (fun i => e.factorization i) idx j) →
      let label := endpointClass he fe idx 3
      (Finset.univ.image label).card = 3 →
      ∃ (t y R S U : ℚ) (sa sb sc : Bool) (s : Bool × Bool),
        AffineCover upperCover (1309,85,385) (((a-b:ℤ):ℚ)/(f : ℚ)^2) t y ∧
        t = 1309*R^4 ∧ t+51 = 85*S^4 ∧ t+4851 = 385*U^4 ∧
        signedA t y = ((signInt sa*edgeProduct w : ℤ) : ℚ)/(f : ℚ)^2 ∧
        signedB t y = ((signInt sb*minusCorners w : ℤ) : ℚ)/(f : ℚ)^2 ∧
        signedC t y = ((signInt sc*plusCorners w : ℤ) : ℚ)/(f : ℚ)^2 ∧
        f = (R.den*R.num.natAbs)*((S.num.natAbs/2)*(U.num.natAbs/2)) ∧
        (signBlock label s)^4 < 75*f^2 ∧
        (R.den*R.num.natAbs ∣ signBlock label s ∨
          (S.num.natAbs/2)*(U.num.natAbs/2) ∣ signBlock label s) := by
  classical
  intro e he fe prim inj sq w u π idx wn off norm bound words label count
  have f0 : (f : ℚ) ≠ 0 := by exact_mod_cast fp.ne'
  have fixed : |normalizedCorner e (a+b)|=24/25 := by
    rw [normalizedCorner, edge]
    have E : (e : ℚ) = 5*(f : ℚ) := by dsimp [e]; push_cast; ring
    rw [E]
    push_cast
    rw [show 24*(f:ℚ)^2/(5*f)^2=24/25 by field_simp [f0]; ring, abs_of_pos (by norm_num)]
  have pair : EdgePole.EdgePair a b (a+b) (a-b) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨mod8, no5⟩ := EdgePole.primitive_fifth_support fp prim sq pair fixed
  have H := EdgePole.edge_to_six he sq pair fixed
  rw [EdgePole.scaled_edge fp] at H
  obtain ⟨t,y,h,test⟩ := (six_iff_single_cover H.1 H.2.1).mp H.2.2
  obtain ⟨R,S,U,et,es,eu⟩ := single_cover_fourth_powers h test.1
  have q : CoupledQuartics R S U := ⟨by linear_combination (es-et)/17,by linear_combination (eu-et)/77⟩
  have odd : Odd R.den := by
    apply Nat.odd_iff.mpr
    by_contra ne
    have hd : 2∣R.den := Nat.dvd_of_mod_eq_zero (by omega)
    exact (by decide : ¬2%8=1) (first_test_denominator_units h et q test.1 (by decide) hd).2.1
  obtain ⟨bs,cu,_⟩ := coupled_integer_blocks q odd
  let m := R.den*R.num.natAbs
  let n := (S.num.natAbs/2)*(U.num.natAbs/2)
  have prod : f = m*n := by
    have height := (EdgePole.primitive_edge_den fp prim sq pair fixed).symm.trans (quartic_height h et q)
    simpa [m, n, mul_assoc] using EdgePole.quartic_root_product height (coupled_integer_content q odd) bs cu
  have hy : y ≠ 0 := by
    intro z
    have ht := h.1
    have pos : 0 < t*(t+51)*(t+4851) := by positivity
    exact pos.ne' (by simpa [z] using h.2.2.1.symm)
  obtain ⟨sa,sb,sc,ea,eb,ec⟩ := signed_upper_lift_from_words fp edge w
    (fun j => by rw [wn]; dsimp [e]; ring) off hy h.2.2.1 h.2.2.2.1
  have den : offsetDens e a b 2 = (5:ℕ)^2 :=
    EdgeBinaryDenominator.den_of_24_25 (by simpa [directions] using fixed)
  have fit (j) : |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j| := by
    rw [← abs_offset_unit_mul (words j).1, ← (words j).2, off]
  have support (i : f.primeFactors) :
      ((i : ℕ) ∣ m → (label i).1 = decide (sb ≠ sc)) ∧
      ((i : ℕ) ∣ n → (label i).1 = !(decide (sb ≠ sc))) := by
    let p : ℕ := i
    let l := liftPrime he fe i
    obtain ⟨pp,pf,_⟩ := Nat.mem_primeFactors.mp i.property
    change p.Prime at pp
    change p ∣ f at pf
    let _ : Fact p.Prime := ⟨pp⟩
    have p8 := mod8 p pp pf
    have large : 17 ≤ p := by
      by_contra! hsmall
      have E : p=9 := by have := pp.two_le; omega
      exact (by decide : ¬ Nat.Prime 9) (E ▸ pp)
    have pn : ¬ p ∣ 5 := fun d =>
      no5 (((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp d) ▸ pf)
    have pe : p ∣ e := pf.trans fe
    have ends := (EdgeBinaryDenominator.complementary_indices_at_edge he prim inj sq den
      π idx norm bound fit l pn).2
    have no := (EdgeBinaryDenominator.complementary_prime_at_edge he prim inj sq den pp pe pn).2.2
    have oz (j) (ne : j ≠ 2) : (offset (w j) : ZMod p) ≠ 0 := by
      intro z
      have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (show (offset (w j) : ZMod p) = 0 from z)
      rw [off, Int.natCast_dvd] at zz
      have hpd := zz
      have hz := Int.natAbs_ne_zero.mpr (OffsetProductOverlap.direction_ne_zero inj j)
      have pep := pp.factorization_pos_of_dvd hz hpd
      rw [no j ne] at pep
      exact (Nat.lt_irrefl _ pep)
    have rz (j) : (normZ (w j) : ZMod p) = 0 := by
      rw [wn,Int.cast_pow,Int.cast_natCast,(ZMod.natCast_eq_zero_iff e p).mpr pe,zero_pow (by decide)]
    have roots (j) :
        (plusRoot (w j) : ZMod p)^2 = (offset (w j) : ZMod p) ∧
        (minusRoot (w j) : ZMod p)^2 = -(offset (w j) : ZMod p) := by
      obtain ⟨P,Q⟩ := word_square_roots (w j)
      constructor
      · simpa [rz j] using congrArg (fun z : ℤ => (z : ZMod p)) P
      · simpa [rz j] using congrArg (fun z : ℤ => (z : ZMod p)) Q
    have root_ne (j) (ne : j ≠ 2) :
        (plusRoot (w j) : ZMod p) ≠ 0 ∧ (minusRoot (w j) : ZMod p) ≠ 0 := by
      constructor
      · intro z
        exact oz j ne (by simpa [z] using (roots j).1.symm)
      · intro z
        exact (neg_ne_zero.mpr (oz j ne)) (by simpa [z] using (roots j).2.symm)
    have two : (2 : ZMod p) ≠ 0 := by
      intro z
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp z)
      omega
    have sn (s : Bool) : (signInt s : ZMod p) ≠ 0 := by cases s <;> simp [signInt]
    have az : ((signInt sa*edgeProduct w : ℤ) : ZMod p) ≠ 0 := by
      push_cast [edgeProduct]
      exact mul_ne_zero (sn sa) (mul_ne_zero (root_ne 3 (by decide)).1 (root_ne 3 (by decide)).2)
    have cz : (plusCorners w : ZMod p) ≠ 0 := by
      push_cast [plusCorners]
      exact mul_ne_zero (mul_ne_zero two (root_ne 0 (by decide)).1) (root_ne 1 (by decide)).1
    have csq : (minusCorners w : ZMod p)^2 = (plusCorners w : ZMod p)^2 := by
      push_cast [minusCorners, plusCorners]
      simp only [mul_pow, (roots 0).1, (roots 1).1, (roots 0).2, (roots 1).2]
      ring
    obtain ⟨D,A,B,C,G⟩ := quartic_prime_groups_of_signed_lift pp large fp pf az hy
      h.2.2.1 h.2.2.2.1 et es eu ea eb ec
    have nod : ((signInt sa*edgeProduct w : ℤ) : ZMod p) ≠
        -((signInt sa*edgeProduct w : ℤ) : ZMod p) := by
      intro eq
      exact mul_ne_zero two az (by linear_combination eq)
    have oddp : (l : ℕ) % 2 = 1 := by change p % 2 = 1; omega
    have corners : (minusCorners w : ZMod p) = (plusCorners w : ZMod p) ↔ idx l 0 ≠ idx l 1 :=
      corner_products_eq_iff_distinct_endpoints he l oddp w u π idx norm
        (fun j => (words j).1) (fun j => (words j).2) wn (oz 0 (by decide)) (oz 1 (by decide))
        (ends 0 (by decide)) (ends 1 (by decide))
    have bit := endpoint_bit he fe idx i ends
    have testBit : ((signInt sb*minusCorners w : ℤ) : ZMod p) =
        ((signInt sc*plusCorners w : ℤ) : ZMod p) ↔ (label i).1 = decide (sb ≠ sc) := by
      push_cast
      rw [signed_corner_equality two cz csq, corners]
      have nebit : idx l 0 ≠ idx l 1 ↔ (label i).1 ≠ true := not_congr bit.symm
      rw [nebit]
      exact signed_bit _ _ _
    constructor
    · intro d
      change p ∣ m at d
      exact testBit.mp (G.mp (pp.dvd_mul.mp d))
    · intro d
      change p ∣ n at d
      have ne : ((signInt sb*minusCorners w : ℤ) : ZMod p) ≠
          ((signInt sc*plusCorners w : ℤ) : ZMod p) := by
        rcases pp.dvd_mul.mp d with dl|dr
        · obtain ⟨bp,cp⟩ := B.mp (dl.trans (Nat.div_dvd_of_dvd bs))
          rw [bp,cp]
          exact Ne.symm nod
        · obtain ⟨bp,cp⟩ := C.mp (dr.trans (Nat.div_dvd_of_dvd cu))
          rw [bp,cp]
          exact nod
      exact opposite_bit _ _ (mt testBit.mpr ne)
  have cap := physical_sign_block_bound fp no5 prim inj sq fixed π idx norm bound fit
  refine ⟨t,y,R,S,U,sa,sb,sc,?_⟩
  obtain ⟨bit, single⟩ := three_classes_force_a_merge _ count
  by_cases eq : bit = decide (sb ≠ sc)
  · obtain ⟨s, ds⟩ := block_of_bit fp (prod ▸ dvd_mul_right m n) label bit single
      (fun i di => ((support i).1 di).trans eq.symm)
    exact ⟨s,h,et,es,eu,ea,eb,ec,prod,cap s,Or.inl ds⟩
  · have eq' : bit = !(decide (sb ≠ sc)) := opposite_bit _ _ eq
    have dn : n ∣ f := by rw [prod]; exact dvd_mul_left n m
    obtain ⟨s, ds⟩ := block_of_bit fp dn label bit single
      (fun i di => ((support i).2 di).trans eq'.symm)
    exact ⟨s,h,et,es,eu,ea,eb,ec,prod,cap s,Or.inr ds⟩

#print axioms three_classes_of_primitive_edge

end MagicSquareCenter.EdgeBinaryQuartic
