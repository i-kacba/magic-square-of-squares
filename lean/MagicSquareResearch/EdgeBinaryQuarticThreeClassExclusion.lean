import MagicSquareResearch.EdgeBinaryQuarticExactNorm
import MagicSquareResearch.EdgeBinaryQuarticLinearFinish
import MagicSquareResearch.EdgeLinearFactorTransferBlocks

/-! A primitive board at 24/25 cannot occupy exactly three physical classes. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open MagicSquares.Witness.SmoothEdge MagicSquares.Witness.EdgeSieve

set_option maxHeartbeats 600000 in
/-- Three physical endpoint classes force the repeated-cell abscissa on
one upper lift of the actual primitive grid. -/
theorem primitive_edge_not_three_classes {f : ℕ} {a b : ℤ} (fp : 0 < f)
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
      (Finset.univ.image (endpointClass he fe idx 3)).card ≠ 3 := by
  classical
  intro e he fe prim inj sq w u π idx wn off norm bound words count
  have f0 : (f : ℚ) ≠ 0 := by exact_mod_cast fp.ne'
  have fixed : |normalizedCorner e (a+b)|=24/25 := by
    rw [normalizedCorner,edge]
    have E : (e : ℚ) = 5*(f : ℚ) := by dsimp [e]; push_cast; ring
    rw [E]
    push_cast
    rw [show 24*(f:ℚ)^2/(5*f)^2=24/25 by field_simp [f0]; ring, abs_of_pos (by norm_num)]
  have pair : EdgePole.EdgePair a b (a+b) (a-b) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨mod8,no5⟩ := EdgePole.primitive_fifth_support fp prim sq pair fixed
  obtain ⟨t,y,R,S,U,η,sa,sb,sc,s,g,x,z,Q,h,et,es,eu,ea,eb,ec,_,_,_,_,prod,gn,hx,hz,eqQ,_,cases⟩ :=
    exact_merged_corner_norm fp edge prim inj sq w u π idx wn off norm bound words count
  let m := R.den*R.num.natAbs
  let n := (S.num.natAbs/2)*(U.num.natAbs/2)
  let label := endpointClass he fe idx 3
  let F := signBlock label s
  change f=m*n at prod
  change x^2+z^2=((F:ℤ)^2:ℤ)*Q at eqQ
  change (F=m ∧ normZ Q=900 ∧ normZ x=(5*(n:ℤ))^2 ∧ normZ z=(5*(n:ℤ))^2 ∧ _) ∨
    (F=n ∧ normZ Q=1600 ∧ normZ x=(5*(m:ℤ))^2 ∧ normZ z=(5*(m:ℤ))^2 ∧ _) at cases
  have dD : R.den∣f := by
    rw [prod]
    exact (dvd_mul_right _ R.num.natAbs).trans (dvd_mul_right m n)
  have odd : Odd R.den := by
    apply Nat.odd_iff.mpr
    by_contra no
    have d : 2∣R.den := Nat.dvd_of_mod_eq_zero (by omega)
    exact (by decide : ¬2%8=1) (mod8 2 Nat.prime_two (d.trans dD))
  have quartics : CoupledQuartics R S U :=
    ⟨by linear_combination (es-et)/17,by linear_combination (eu-et)/77⟩
  obtain ⟨bs,cu,_⟩ := coupled_integer_blocks quartics odd
  have large (p : ℕ) (pp : p.Prime) (pd : p∣f) : 17≤p := by
    have r := mod8 p pp pd
    by_contra! hsmall
    have E : p=9 := by have := pp.two_le; omega
    exact (by decide : ¬Nat.Prime 9) (E ▸ pp)
  obtain ⟨k,kp,fk,co⟩ := block_coprime_remainder fp no5 label s
  change f=F*k at fk
  change F.Coprime (5*k) at co
  have Fp : 0<F := Nat.pos_of_dvd_of_pos (show F∣f from ⟨k,fk⟩) fp
  have companion {a b : ℕ} (e : F=a) (p : f=a*b) : k=b := by
    have eq : a*k=a*b := (fk.trans (by rw [e])).symm.trans p
    have ap : 0<a := e ▸ Fp
    exact Nat.eq_of_mul_eq_mul_left ap eq
  have nz : normZ z=(5*(k:ℤ))^2 := by
    rcases cases with ⟨eq,_,_,nz,_⟩|⟨eq,_,_,nz,_⟩
    · simpa [companion eq prod] using nz
    · simpa [companion eq (prod.trans (Nat.mul_comm m n))] using nz
  have denn : offsetDens e a b 2 = (5:ℕ)^2 :=
    EdgeBinaryDenominator.den_of_24_25 (by simpa [directions] using fixed)
  have units (p : ℕ) (pp : p.Prime) (pF : p∣F) :
      (normZ z : ZMod p) ≠ 0 ∧ (offset (w 0) : ZMod p) ≠ 0 ∧
        (offset (w 3) : ZMod p) ≠ 0 := by
    let _ : Fact p.Prime := ⟨pp⟩
    have df := pF.trans (show F∣f from ⟨k,fk⟩)
    have nof : ¬p∣5 := by
      intro d
      have E := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp d
      exact no5 (E ▸ df)
    have nob : ¬p∣5*k := fun d => pp.ne_one (Nat.eq_one_of_dvd_coprimes co pF d)
    have a0 : (((5*k:ℕ):ZMod p))≠0 := by
      intro e
      exact nob ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have nzq : (normZ z : ZMod p) ≠ 0 := by
      rw [nz]
      push_cast
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using pow_ne_zero 2 a0
    have vals := (EdgeBinaryDenominator.complementary_prime_at_edge he prim inj sq denn pp
      (df.trans fe) nof).2.2
    have offs (j : Fin 4) (ne : j ≠ 2) : (offset (w j) : ZMod p) ≠ 0 := by
      intro e
      have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e
      rw [off,Int.natCast_dvd] at d
      have hz := Int.natAbs_ne_zero.mpr (OffsetProductOverlap.direction_ne_zero inj j)
      have pep := pp.factorization_pos_of_dvd hz d
      rw [vals j ne] at pep
      exact Nat.lt_irrefl _ pep
    exact ⟨nzq,offs 0 (by decide),offs 3 (by decide)⟩
  have hsum : ((F^2:ℕ):G)∣x^2+z^2 := ⟨Q,by
    simpa only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using eqQ⟩
  have equal : normZ x=normZ z := by
    rcases cases with ⟨_,_,u,v,_⟩|⟨_,_,u,v,_⟩ <;> exact u.trans v.symm
  have transfer := split_merged_linear_factors fp edge h et es eu bs cu large
    w u π idx s sa sb sc wn off words norm ea eb ec
    (show w 0=g*x from hx) hz equal units hsum
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff sq).mp inj
  apply EdgePole.noncollision fp ha hb pair fixed
  apply assigned_merged_pair_collision fp h et es eu mod8 prod
  rcases cases with ⟨eq,N,nx,nz,_⟩|⟨eq,N,nx,nz,_⟩
  · left
    have H := transfer.1 eq
    exact ⟨N,by simpa only [eq] using eqQ,nx,nz,linear_factor_split_witnesses H.1 H.2⟩
  · right
    have H := transfer.2 eq
    exact ⟨N,by simpa only [eq] using eqQ,nx,nz,linear_factor_split_witnesses H.1 H.2⟩

#print axioms primitive_edge_not_three_classes

end MagicSquareCenter.EdgeBinaryQuartic
