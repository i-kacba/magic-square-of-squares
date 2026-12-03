import MagicSquareResearch.CenterOffsetDenominator
import MagicSquareResearch.CenterRankThree
import Mathlib.Data.Nat.Squarefree

/-! Arithmetic of squarefree physical columns and products of disjoint prime fibers. -/
namespace MagicSquareCenter.OffsetDenominator.Profile
open ThreePrimeResidual GaussianWords PhaseRelations

def offsetGCD (e : ℕ) (a b : ℤ) (j : Fin 4) := e.gcd (directions a b j).natAbs

private theorem denominator_square {e : ℕ} {d : ℤ} (he : 0<e) (sf : Squarefree e) (nz : d.natAbs≠0)
    (lift : ∀ p : ℕ, p.Prime → p ∣ e → p ∣ d.natAbs → p^2 ∣ d.natAbs) :
    (normalizedCorner e d).den=(e/e.gcd d.natAbs)^2 := by
  let g := e.gcd d.natAbs
  have ge : g ∣ e := Nat.gcd_dvd_left ..
  have gs := sf.squarefree_of_dvd ge
  have large : g^2 ∣ d.natAbs := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ gs.ne_zero) nz).mp
    intro p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases h : p.Prime ∧ p ∣ g
    · rw [Nat.factorization_eq_one_of_squarefree gs h.1 h.2,mul_one]
      exact (h.1.pow_dvd_iff_le_factorization nz).mp
        (lift p h.1 (h.2.trans ge) (h.2.trans (Nat.gcd_dvd_right ..)))
    · by_cases pr : p.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun dv => h ⟨pr,dv⟩),mul_zero]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ pr,mul_zero]
        exact Nat.zero_le _
  have E : (e^2).gcd d.natAbs=g^2 := Nat.dvd_antisymm gcd_pow_left_dvd_pow_gcd
    (Nat.dvd_gcd (pow_dvd_pow_of_dvd ge 2) large)
  rw [corner_den he,E]
  change e^2/g^2=(e/g)^2
  obtain ⟨n,hn⟩ := ge
  conv_lhs => lhs; rw [hn,mul_pow]
  conv_rhs => arg 1; lhs; rw [hn]
  simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero gs.ne_zero),
    Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero gs.ne_zero) 2)]

/-- Squarefree columns have an exact square denominator. The prime support
of their gcd with the center consists precisely of their zero row entries. -/
theorem squarefree_column {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (j : Fin 4) :
    (normalizedCorner e (directions a b j)).den=(e/offsetGCD e a b j)^2 ∧
    ∀ i : e.primeFactors, (i:ℕ) ∣ offsetGCD e a b j ↔ weight (e.factorization i) (idx i j)=0 := by
  let d := directions a b j
  have fits : Physical.Fits (columnWords π (fun i => e.factorization i) idx) a b :=
    ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have nz : d.natAbs≠0 := by
    intro z
    apply (MagicNumbers.magnitudes_of_fits distinct fits).1 j
    apply abs_eq_zero.mp
    rw [fit,show directions a b j=0 from Int.natAbs_eq_zero.mp z,abs_zero]
  have loc (i : e.primeFactors) :
      ((i:ℕ) ∣ d.natAbs ↔ idx i j=1) ∧ (idx i j=1 → (i:ℕ)^2 ∣ d.natAbs) := by
    obtain ⟨pr,pe,_⟩ := Nat.mem_primeFactors.mp i.property
    have one := Nat.factorization_eq_one_of_squarefree sf pr pe
    have V := physical_offset_valuations he prim sq π idx norm bound fit i j
    dsimp only at V
    rw [one] at V
    have B := bound i j
    rw [one] at B
    have bal (E : idx i j=1) : (i:ℕ)^2 ∣ d.natAbs := by
      exact Int.natCast_dvd.mp (by exact_mod_cast V.2.2 E)
    refine ⟨⟨fun h => ?_,fun E => (dvd_pow_self _ (by decide : 2≠0)).trans (bal E)⟩,bal⟩
    by_contra ne
    have pos := pr.factorization_pos_of_dvd nz h
    have val := V.2.1 ne
    change d.natAbs.factorization i=_ at val
    omega
  constructor
  · apply denominator_square he sf nz
    intro p pr pe pd
    let i : e.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨pr,pe,he.ne'⟩⟩
    exact (loc i).2 ((loc i).1.mp pd)
  · intro i
    obtain ⟨pr,pe,_⟩ := Nat.mem_primeFactors.mp i.property
    have one := Nat.factorization_eq_one_of_squarefree sf pr pe
    have divisor : (i:ℕ) ∣ offsetGCD e a b j ↔ (i:ℕ) ∣ d.natAbs :=
      ⟨fun h => h.trans (Nat.gcd_dvd_right ..),fun h => Nat.dvd_gcd pe h⟩
    rw [divisor,(loc i).1,one,weight]
    simp [sub_eq_zero]

def primeGroup {e : ℕ} (F : e.primeFactors → Fin 4) (t : Fin 4) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i => F i=t), (i:ℕ)

theorem group_support {e : ℕ} (F : e.primeFactors → Fin 4) (t : Fin 4) {p : ℕ} (hp : p.Prime) :
    p ∣ primeGroup F t ↔ ∃ i : e.primeFactors, (i:ℕ)=p ∧ F i=t := by
  rw [primeGroup,hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i,mem,div⟩
    exact ⟨i,((Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp i.property).1).mp div).symm,
      (Finset.mem_filter.mp mem).2⟩
  · rintro ⟨i,rfl,type⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,type⟩,dvd_refl _⟩

theorem group_product {e : ℕ} (sf : Squarefree e) (F : e.primeFactors → Fin 4) :
    (∏ t, primeGroup F t)=e := by
  rw [show (∏ t, primeGroup F t)=∏ i : e.primeFactors, (i:ℕ) from Finset.prod_fiberwise ..]
  have one (i : e.primeFactors) : e.factorization i=1 :=
    Nat.factorization_eq_one_of_squarefree sf (Nat.mem_primeFactors.mp i.property).1
      (Nat.mem_primeFactors.mp i.property).2.1
  simpa only [one,pow_one] using (Nat.prod_primeFactors_coe_pow_factorization sf.ne_zero).symm

theorem groups_coprime {e : ℕ} (F : e.primeFactors → Fin 4) {t u : Fin 4} (ne : t≠u) :
    (primeGroup F t).Coprime (primeGroup F u) := by
  apply Nat.coprime_of_dvd'
  intro p hp a b
  obtain ⟨i,rfl,I⟩ := (group_support F t hp).mp a
  obtain ⟨l,H,L⟩ := (group_support F u hp).mp b
  exact (ne (I.symm.trans ((congrArg F (Subtype.ext H).symm).trans L))).elim

#print axioms squarefree_column
end MagicSquareCenter.OffsetDenominator.Profile
