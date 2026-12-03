import MagicSquareResearch.OneInteriorPhaseCore
import MagicSquareResearch.SquareOrthant

/-! A coherent retained triple cannot have a row strict on all its columns. -/
namespace MagicSquareCenter.OneInteriorPhase
open ThreePrimeResidual ThreePrimeResidual.Physical GlobalQuartet
open GaussianWords PhaseRelations

private def orient (s : Bool) (z : G) : G := if s then z else star z

private def orientedIndex (r c : Bool) (k t : ℕ) : ℕ := if r=c then t else 2*k-t

private theorem orient_norm (s : Bool) (z : G) : normZ (orient s z)=normZ z := by
  cases s <;> simp [orient,normZ_star]

private theorem oriented_block (z : G) (r c : Bool) {k t : ℕ} (ht : t≤2*k) :
    orient c (TwoPrimeCenter.block z k t) =
      TwoPrimeCenter.block (orient r z) k (orientedIndex r c k t) := by
  have E : 2*k-(2*k-t)=t := by omega
  cases r <;> cases c <;> simp [orient,orientedIndex,TwoPrimeCenter.block,E,star_pow,star_mul] <;> ac_rfl

private theorem oriented_weight (r c : Bool) {k t : ℕ} (ht : t≤2*k) :
    weight k (orientedIndex r c k t)=(signInt r:ℚ)*(signInt c:ℚ)*weight k t := by
  have complement : weight k (2*k-t)= -weight k t := by
    unfold weight
    rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_ofNat,←neg_div]
    congr 1
    ring
  cases r <;> cases c <;> simp [orientedIndex,signInt,complement]

/-- Row and column signs on any retained triple still give a common primitive
factor when the omitted column is arbitrary. One strict row supplies an
extra rational prime in the norm of the common factor. -/
theorem strict_orthant_triple_excluded {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (p : e.primeFactors) (o : Fin 4) (r : e.primeFactors → Bool) (c : Fin 4 → Bool)
    (nonneg : ∀ i j, j≠o → 0≤(signInt (r i):ℚ)*(signInt (c j):ℚ)*
      weight (e.factorization i) (idx i j))
    (strict : ∀ j, j≠o → 0<(signInt (r p):ℚ)*(signInt (c j):ℚ)*
      weight (e.factorization p) (idx p j)) : False := by
  classical
  let k (i : e.primeFactors) := e.factorization i
  let W := columnWords π k idx
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have positive (i : e.primeFactors) : 0<k i := BinaryDepthPhase.depth_pos he i
  have mod4 (i : e.primeFactors) : (i:ℕ)%4=1 :=
    primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq
  let d (i : e.primeFactors) := k i + if i=p then 1 else 0
  let t (i : e.primeFactors) (j : Fin 4) := orientedIndex (r i) (c j) (k i) (idx i j)
  have enough (i : e.primeFactors) {j : Fin 4} (hj : j≠o) : d i≤t i j := by
    have K : 0<(k i:ℚ) := by exact_mod_cast positive i
    have eq := oriented_weight (r i) (c j) (bound i j)
    change weight (k i) (t i j)=_ at eq
    by_cases h : i=p
    · subst i
      have P := strict j hj
      rw [←eq,weight] at P
      have N : k p<t p j := by exact_mod_cast sub_pos.mp ((div_pos_iff_of_pos_right K).mp P)
      simpa [d] using N
    · have P := nonneg i j hj
      rw [←eq,weight] at P
      have Q : (k i:ℚ)≤(t i j:ℚ) := by
        have E := (le_div_iff₀ K).mp P
        linarith
      have N : k i≤t i j := by exact_mod_cast Q
      simpa [d,h] using N
  let A (i : e.primeFactors) : EFEComposite.PrimeRow :=
    ⟨orient (r i) (π i),i,d i,(hp i).1,by have := mod4 i; omega,
      by have := positive i; dsimp [d]; omega,(orient_norm (r i) (π i)).trans (norm i)⟩
  let rows := (Finset.univ : Finset e.primeFactors).toList.map A
  let g := EFEComposite.aggregate rows
  have gprod : g=∏ i : e.primeFactors, orient (r i) (π i)^d i := by
    dsimp only [g,rows]
    rw [EFEComposite.aggregate,List.map_map,Finset.prod_map_toList]
    rfl
  have gprim : EFEComposite.Primitive g := by
    apply EFEComposite.aggregate_primitive
    apply List.pairwise_map.mpr
    exact (Finset.univ : Finset e.primeFactors).nodup_toList.imp
      (fun ne eq => ne (Subtype.val_injective eq))
  have gOdd : Odd (normZ g) := EFEComposite.aggregate_odd rows
  have nNat : EFEComposite.aggregateNorm rows=e*(p:ℕ) := by
    dsimp only [rows]
    rw [EFEComposite.aggregateNorm,List.map_map,Finset.prod_map_toList]
    change (∏ i : e.primeFactors, (i:ℕ)^d i)=_
    simp only [d,pow_add,Finset.prod_mul_distrib]
    have root : (∏ i : e.primeFactors, (i:ℕ)^k i)=e :=
      (Nat.prod_primeFactors_coe_pow_factorization he.ne').symm
    rw [root]
    congr 1
    rw [Finset.prod_eq_single_of_mem p (Finset.mem_univ _)]
    · simp
    · intro i _ ne
      simp [ne]
  have gNorm : normZ g=(e:ℤ)*((p:ℕ):ℤ) := by
    rw [EFEComposite.norm_aggregate,nNat,Nat.cast_mul]
  have common {j : Fin 4} (hj : j≠o) : g∣W j ∨ g∣star (W j) := by
    have E : orient (c j) (W j)=
        ∏ i : e.primeFactors, TwoPrimeCenter.block (orient (r i) (π i)) (k i) (t i j) := by
      calc
        _ = ∏ i : e.primeFactors, orient (c j) (TwoPrimeCenter.block (π i) (k i) (idx i j)) := by
          cases c j <;> simp [orient,W,columnWords,star_prod]
        _ = _ := Finset.prod_congr rfl (fun i _ => oriented_block (π i) (r i) (c j) (bound i j))
    have D : g∣orient (c j) (W j) := by
      rw [gprod,E]
      apply Finset.prod_dvd_prod_of_dvd
      intro i _
      unfold TwoPrimeCenter.block
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (enough i hj)) _
    cases h : c j
    · exact Or.inr (by simpa [orient,h] using D)
    · exact Or.inl (by simpa [orient,h] using D)
  have F : Physical.Fits W a b := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have nz := (MagicNumbers.magnitudes_of_fits distinct F).1
  have L := MagicNumbers.layout_of_fits F
  have WNorm (j : Fin 4) : normZ (W j)=(e:ℤ)^2 := by
    have eq := congrArg (fun n : ℕ => (n:ℤ)) (columnWords_norm he π idx norm bound j)
    rw [GaussianInt.abs_natCast_norm,Nat.cast_pow,←normZ_eq] at eq
    exact eq
  have oddE : Odd ((e:ℤ)^2) := by
    have E : Odd (e:ℤ) := by exact_mod_cast primitive_center_odd prim sq
    exact E.pow
  have height := layout_common_factor gprim gOdd (show 0<(e:ℤ)^2 by positivity)
    oddE WNorm nz L o (fun j => common (TwoPrimeCenter.retained_ne o j))
  have simple := height.trans_le (mul_le_mul_of_nonneg_right
    (show (if o.val<2 then (2:ℤ) else 3)≤3 by split <;> decide) (sq_nonneg (e:ℤ)))
  have cap : (((p:ℕ):ℤ))^2<3 := by
    apply lt_of_mul_lt_mul_left (a:=(e:ℤ)^2) _ (by positivity)
    rw [gNorm] at simple
    nlinarith only [simple]
  have floor : (5:ℤ)≤((p:ℕ):ℤ) := by
    exact_mod_cast TwoPrimeCenter.prime_floor (hp p).1 (mod4 p)
  have low := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) floor 2
  omega

#print axioms strict_orthant_triple_excluded
end MagicSquareCenter.OneInteriorPhase

