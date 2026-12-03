import MagicSquareResearch.GlobalQuartetValuations
import MagicSquareResearch.GlobalQuartetRank
import MagicSquareResearch.ResidueBranches
import MagicSquareResearch.WitnessDescent

/-! Integer realizations of the sign matrix and its precise consequence for
primitive nine-cell grids. The prime indices are the actual divisors of e. -/

namespace GlobalQuartet

open MagicSquareCenter

private def plusCell : Fin 4 → Fin 3 × Fin 3 := ![(0,0),(0,2),(2,1),(1,2)]
private def minusCell : Fin 4 → Fin 3 × Fin 3 := ![(2,2),(2,0),(0,1),(1,0)]

private theorem grid_pairs {e : ℕ} {a b : ℤ}
    (hi : (grid ((e:ℤ)^2) a b).Injective2)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    (∀ j, directions a b j ≠ 0) ∧ Function.Injective (fun j => |directions a b j|) ∧
    ∀ j, ∃ u v : ℕ, (u:ℤ)^2=(e:ℤ)^2+directions a b j ∧
      (v:ℤ)^2=(e:ℤ)^2-directions a b j := by
  let G := grid ((e:ℤ)^2) a b
  have pos (j) : G (plusCell j).1 (plusCell j).2=(e:ℤ)^2+directions a b j := by
    fin_cases j <;> simp [G,grid,plusCell,directions] <;> ring
  have neg (j) : G (minusCell j).1 (minusCell j).2=(e:ℤ)^2-directions a b j := by
    fin_cases j <;> simp [G,grid,minusCell,directions] <;> ring
  have apart : ∀ i j, plusCell i ≠ minusCell j := by decide
  have inj : Function.Injective plusCell := by decide
  have same {x y : Fin 3 × Fin 3} (h : G x.1 x.2=G y.1 y.2) : x=y :=
    Prod.ext (hi h).1 (hi h).2
  refine ⟨?_,?_,?_⟩
  · intro j hz
    exact apart j j (same (by rw [pos,neg,hz,add_zero,sub_zero]))
  · intro i j h
    rcases abs_eq_abs.mp h with H|H
    · exact inj (same (by rw [pos,pos,H]))
    · exact (apart i j (same (by rw [pos,neg,H,sub_eq_add_neg]))).elim
  · intro j
    obtain ⟨u,hu⟩ := (hs (plusCell j).1 (plusCell j).2).2
    obtain ⟨v,hv⟩ := (hs (minusCell j).1 (minusCell j).2).2
    exact ⟨u,v,hu.symm.trans (pos j),hv.symm.trans (neg j)⟩

theorem pair_phase_factorization {e : ℕ} (he : 0<e) (π : e.primeFactors → GaussianInt)
    (hn : ∀ i, (π i).norm.natAbs=(i:ℕ))
    (g : e.primeFactors → ℂˣ)
    (hg : ∀ i, (g i:ℂ)=gaussPhase (π i)^(2*e.factorization i))
    {d : ℤ} {u v : ℕ} (hu : (u:ℤ)^2=(e:ℤ)^2+d) (hv : (v:ℤ)^2=(e:ℤ)^2-d)
    (cop : d.natAbs.Coprime e) :
    ∃ (s : e.primeFactors → Bool) (w : GaussianInt),
      w.norm.natAbs=e^2 ∧ (w*w).im=d ∧
      (gaussPhase w=(signedPhase g s:ℂˣ) ∨ gaussPhase w= -(signedPhase g s:ℂˣ)) ∧
      (∀ i, phaseExponent (π i) w=signInt (s i)*(2*e.factorization i : ℕ)) ∧
      Projects (signedPhase g s) ((d:ℚ)/(e:ℚ)^2) := by
  classical
  obtain ⟨w,hw,hd⟩ := square_pair_integer hu hv
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have N : w.norm.natAbs=∏ i : e.primeFactors, (i:ℕ)^(2*e.factorization i) := by
    rw [hw]
    calc e^2 = (∏ i : e.primeFactors, (i:ℕ)^(e.factorization i))^2 :=
          congrArg (·^2) (Nat.prod_primeFactors_coe_pow_factorization he.ne')
         _ = _ := by simp only [←Finset.prod_pow,←pow_mul,Nat.mul_comm]
  obtain ⟨s,t,ht,hf⟩ := pure_factorization (fun i : e.primeFactors => (i:ℕ))
    (fun i => 2*e.factorization i) Subtype.val_injective π (fun i => (hp i).1) hn
    Finset.univ w N (fun i _ => primitive_gaussian_of_offset (hp i).1 (hp i).2.1 cop hd)
  have val : gaussPhase w=gaussPhase t*(signedPhase g s:ℂˣ) := by
    rw [hf,gaussPhase_mul,gaussPhase_prod]
    congr 1
    unfold signedPhase
    rw [Units.coe_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases s i <;> simp [signInt,gaussPhase_pow,gaussPhase_star,hg,inv_pow]
  let W := Units.mk0 (gaussPhase w) (gaussPhase_ne_zero (w:=w) (by
    rintro rfl; exact (pow_ne_zero 2 he.ne') (show e^2=0 from hw.symm)))
  have proj : Projects W ((d:ℚ)/(e:ℚ)^2) := integer_phase_projects he hw hd
  have ledger (i : e.primeFactors) : phaseExponent (π i) w=signInt (s i)*(2*e.factorization i : ℕ) := by
    let f (j : e.primeFactors) := (if s j then π j else star (π j))^(2*e.factorization j)
    have power : f i ∣ w := by
      rw [hf]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) _
    have free := primitive_gaussian_of_offset (hp i).1 (hp i).2.1 cop hd
    rw [phaseExponent_conjugate]
    cases H : s i with
    | true =>
      have M := extreme_multiplicities (π:=π i) (hp i).1 he.ne' (hp i).2.1 (hn i) hw free
        (by simpa [f,H] using power)
      simp [signInt,M.1,M.2]
    | false =>
      have M := extreme_multiplicities (π:=star (π i)) (hp i).1 he.ne' (hp i).2.1
        (by simpa using hn i) hw free (by simpa [f,H] using power)
      simp only [star_star] at M
      simp [signInt,M.1,M.2]
  refine ⟨s,w,hw,hd,?_,ledger,?_⟩
  · rcases unit_phase_sign ht with h|h
    · exact Or.inl (by simpa only [h,one_mul] using val)
    · exact Or.inr (by simpa only [h,neg_one_mul] using val)
  rcases unit_phase_sign ht with h|h
  · have eq : W=signedPhase g s := Units.ext (by simpa [W,h] using val)
    exact eq ▸ proj
  · have eq : -W=signedPhase g s := by
      apply Units.ext
      change -(gaussPhase w)=_
      simp [val,h]
    exact eq ▸ negative_projects proj

/-- All four columns use one fixed prime factor over each rational prime.
The exponents in the quotient by conjugation have magnitude twice the
multiplicity of that prime in e. -/
theorem primitive_grid_matrix {e : ℕ} {a b : ℤ} (he : 0<e)
    (hi : (grid ((e:ℤ)^2) a b).Injective2)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (cop : ∀ j, (directions a b j).natAbs.Coprime e) :
    ∃ (π : e.primeFactors → GaussianInt) (g : e.primeFactors → ℂˣ)
      (s : e.primeFactors → Fin 4 → Bool) (w : Fin 4 → GaussianInt),
      (∀ i, (π i).norm.natAbs=(i:ℕ) ∧ (g i:ℂ)=gaussPhase (π i)^(2*e.factorization i)) ∧
      (∀ j, Projects (signedPhase g (fun i => s i j)) ((directions a b j:ℚ)/(e:ℚ)^2)) ∧
      (∀ j, (w j).norm.natAbs=e^2 ∧ (w j*w j).im=directions a b j ∧
        (gaussPhase (w j)=(signedPhase g (fun i => s i j):ℂˣ) ∨
         gaussPhase (w j)= -(signedPhase g (fun i => s i j):ℂˣ))) ∧
      (∀ i j, phaseExponent (π i) (w j)=signInt (s i j)*(2*e.factorization i : ℕ)) ∧
      LinearIndependent (ZMod 3) (fun j i => (signInt (s i j) : ZMod 3)) ∧
      (Matrix.of fun (j : Fin 4) (i : e.primeFactors) =>
        (phaseExponent (π i) (w j):ℚ)).rank=4 ∧
      4 ≤ e.primeFactors.card := by
  classical
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  choose π hn using fun i : e.primeFactors => gaussian_factor_exists i (hp i).1
    (primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim hs)
  have nπ (i) : π i ≠ 0 := by
    intro h
    exact (hp i).1.ne_zero (calc (i:ℕ) = _ := (hn i).symm
                                _ = 0 := by rw [h]; rfl)
  let g (i : e.primeFactors) := Units.mk0 (gaussPhase (π i)^(2*e.factorization i))
    (pow_ne_zero _ (gaussPhase_ne_zero (nπ i)))
  obtain ⟨nz,uniq,pairs⟩ := grid_pairs hi hs
  have cols (j) : ∃ (t : e.primeFactors → Bool) (w : GaussianInt),
      w.norm.natAbs=e^2 ∧ (w*w).im=directions a b j ∧
      (gaussPhase w=(signedPhase g t:ℂˣ) ∨ gaussPhase w= -(signedPhase g t:ℂˣ)) ∧
      (∀ i, phaseExponent (π i) w=signInt (t i)*(2*e.factorization i : ℕ)) ∧
      Projects (signedPhase g t) ((directions a b j:ℚ)/(e:ℚ)^2) := by
    obtain ⟨u,v,hu,hv⟩ := pairs j
    exact pair_phase_factorization he π hn g (fun _ => rfl) hu hv (cop j)
  choose t w norm imag val ledger ht using cols
  let s (i : e.primeFactors) (j : Fin 4) := t j i
  let A := (a:ℚ)/(e:ℚ)^2
  let B := (b:ℚ)/(e:ℚ)^2
  have E : (e:ℚ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast he.ne')
  have convertD (j : Fin 4) : ![A,B,A+B,A-B] j=(directions a b j:ℚ)/(e:ℚ)^2 := by
    fin_cases j <;> simp [A,B,directions,add_div,sub_div]
  have NZ (j) : ![A,B,A+B,A-B] j ≠ 0 := by
    rw [convertD]; exact div_ne_zero (by exact_mod_cast nz j) E
  have INJ : Function.Injective fun j : Fin 4 => |![A,B,A+B,A-B] j| := by
    intro i j h
    simp only [convertD,abs_div,← Int.cast_abs,div_left_inj' (abs_ne_zero.mpr E)] at h
    exact uniq (by exact_mod_cast h)
  have P (j) : Projects (signedPhase g (fun i => s i j)) (![A,B,A+B,A-B] j) := by
    rw [convertD]; exact ht j
  have li := mod_three_independence g s NZ INJ P
  have q := rational_of_mod_three (fun j i => signInt (s i j)) li
  have weighted : LinearIndependent ℚ (fun j (i : e.primeFactors) =>
      (signInt (s i j):ℚ)*(2*e.factorization i : ℕ)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp q c
    funext i
    have H := congrFun hc i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,←mul_assoc,
      ←Finset.sum_mul] at H
    have K := (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact (mul_eq_zero.mp H).resolve_right (by positivity)
  have R := LinearIndependent.rank_matrix (M:=Matrix.of fun (j : Fin 4) (i : e.primeFactors) =>
    (signInt (s i j):ℚ)*(2*e.factorization i : ℕ)) weighted
  refine ⟨π,g,s,w,fun i => ⟨hn i,rfl⟩,ht,fun j => ⟨norm j,imag j,val j⟩,
    fun i j => ledger j i,li,?_,by simpa using li.fintype_card_le_finrank⟩
  have E' (j i) : (phaseExponent (π i) (w j):ℚ) =
      (signInt (s i j):ℚ)*(2*e.factorization i : ℕ) := by exact_mod_cast ledger j i
  simpa only [E',Fintype.card_fin] using R

/-- A primitive grid with at most three center primes must have a prime
dividing exactly one direction. Other primes can select other directions. -/
theorem primitive_small_support_exception {e : ℕ} {a b : ℤ} (he : 0<e)
    (hi : (grid ((e:ℤ)^2) a b).Injective2)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (small : e.primeFactors.card≤3) :
    ∃ p ∈ e.primeFactors, ∃! j, (p:ℤ) ∣ directions a b j := by
  classical
  by_cases cop : ∀ j, (directions a b j).natAbs.Coprime e
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,bound⟩ := primitive_grid_matrix he hi hs prim cop
    omega
  · push Not at cop
    obtain ⟨j,hj⟩ := cop
    obtain ⟨p,hp,pd,pe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hj
    have D : (p:ℤ) ∣ directions a b j := Int.natAbs_dvd_natAbs.mp (by simpa using pd)
    have split := primitive_center_prime_mod_four hp pe prim hs
    refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pe,he.ne'⟩,j,D,?_⟩
    intro l hl
    by_contra neq
    exact MagicSquares.Witness.no_two_directions hp (by omega) neq
      (primitive_center_prime_not_dvd_both_offsets prim hp pe) ⟨hl,D⟩

/-- The alternative holds on a minimal primitive representative of an
official witness, with the same center, offsets and nine square entries. -/
theorem official_implies_primitive_alternative (h : type_of% @MagicSquares.exists_magic_square_squares) :
    ∃ (e : ℕ) (a b : ℤ), 0<e ∧ (grid ((e:ℤ)^2) a b).Injective2 ∧
      (∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) ∧ Primitive (grid ((e:ℤ)^2) a b) ∧
      (∀ f, AdmissibleCenter f → e≤f) ∧ (∀ p∈e.primeFactors, p%4=1) ∧
      (4≤e.primeFactors.card ∨ ∃ p∈e.primeFactors, ∃! j, (p:ℤ) ∣ directions a b j) := by
  obtain ⟨e,a,b,he,hi,hs,prim,minimal⟩ := official_iff_minimal_primitive_centered.mp h
  refine ⟨e,a,b,he,hi,hs,prim,minimal,?_,?_⟩
  · intro p hp
    obtain ⟨prime,pe,_⟩ := Nat.mem_primeFactors.mp hp
    exact primitive_center_prime_mod_four prime pe prim hs
  · by_cases large : 4≤e.primeFactors.card
    · exact Or.inl large
    · exact Or.inr (primitive_small_support_exception he hi hs prim (by omega))

#print axioms official_implies_primitive_alternative
#print axioms pair_phase_factorization
#print axioms primitive_grid_matrix
#print axioms primitive_small_support_exception

end GlobalQuartet
