import MagicSquareResearch.EdgeBinaryQuarticEdgeContent
import MagicSquareResearch.EdgeBinaryQuarticBlocks
import MagicSquareResearch.AllDepthTripleLightDivisor

/-! A full physical block and the coprime quotients of both original corners. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open AllDepthTripleLight

def gaussianI : G := ⟨0,1⟩

def orientedRoot (s : Bool) (z : G) : G := if s then z else gaussianI*star z

def orientedSquare (s : Bool) (z : G) : G := if s then z^2 else -(star (z^2))

theorem oriented_square_im (s : Bool) (z : G) : (orientedSquare s z).im = offset z := by
  cases s <;> simp only [orientedSquare,offset,Bool.false_eq_true,if_false,if_true,
    Zsqrtd.im_neg,Zsqrtd.im_star,neg_neg]

theorem oriented_square_re (s : Bool) (z : G) : (orientedSquare s z).re = signInt s*(z^2).re := by
  cases s <;> simp only [orientedSquare,signInt,Bool.false_eq_true,if_false,if_true,
    Zsqrtd.re_neg,Zsqrtd.re_star,one_mul,neg_one_mul]

theorem oriented_square_norm (s : Bool) (z : G) : normZ (orientedSquare s z) = (normZ z)^2 := by
  cases s
  · rw [show orientedSquare false z = -(star (z^2)) by rfl,
      normZ_eq,Zsqrtd.norm_neg,←normZ_eq,normZ_star,normZ_pow]
  · exact normZ_pow _ _

theorem oriented_root_sq (s : Bool) (z : G) : (orientedRoot s z)^2=orientedSquare s z := by
  have i2 : gaussianI^2=(-1:G) := by
    ext <;> norm_num [gaussianI,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul]
  cases s
  · rw [show orientedRoot false z=gaussianI*star z by rfl,
      show orientedSquare false z=-star (z^2) by rfl,mul_pow,i2,neg_one_mul,star_pow]
  · rfl

theorem oriented_root_norm (s : Bool) (z : G) : normZ (orientedRoot s z)=normZ z := by
  have ni : normZ gaussianI=1 := by decide
  cases s
  · rw [show orientedRoot false z=gaussianI*star z by rfl,normZ_mul,ni,normZ_star,one_mul]
  · rfl

private theorem side_block_formula (r c : Bool) (x : G) {k t : ℕ} (ht : t ≤ 2*k) :
    side c (TwoPrimeCenter.block x k t) =
      TwoPrimeCenter.block (side r x) k (onSide r c k t) := by
  have E : 2*k-(2*k-t)=t := by omega
  cases r <;> cases c <;>
    simp [side,onSide,TwoPrimeCenter.block,E,star_pow,star_mul] <;> ac_rfl

private theorem aligned_corner_depth {k x y : ℕ} (kp : 0 < k)
    (hx : x=0 ∨ x=2*k) (hy : y=0 ∨ y=2*k) :
    onSide (decide (x ≠ 0)) (decide (decide (x=0) = decide (y=0))) k y = 2*k := by
  have hn : 2*k ≠ 0 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [onSide,hx,hy,hn]

theorem block_coprime_remainder {f : ℕ} (fp : 0 < f) (no5 : ¬5∣f)
    (label : f.primeFactors → Bool × Bool) (s : Bool × Bool) :
    let F := signBlock label s
    ∃ k : ℕ, 0<k ∧ f=F*k ∧ F.Coprime (5*k) := by
  classical
  intro F
  let k := ∏ t ∈ Finset.univ.erase s, signBlock label t
  have mul : F*k=f := (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).trans (sign_block_product fp label)
  have fdiv : F∣f := ⟨k,mul.symm⟩
  have kc : F.Coprime k := Nat.coprime_prod_right_iff.mpr
    (fun t ht => sign_blocks_pairwise fp label (Ne.symm (Finset.mem_erase.mp ht).1))
  have fc : F.Coprime 5 := ((Nat.prime_five.coprime_iff_not_dvd).mpr
    (fun h => no5 (h.trans fdiv))).symm
  have kp : 0<k := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,mul_zero] at mul
    exact fp.ne' mul.symm
  exact ⟨k,kp,mul.symm,fc.mul_right kc⟩

/-- Each corner quotient has norm supported off the whole physical block.
Its coprimality with the conjugated block follows from that exact norm. -/
theorem corner_quotients_of_physical_block {f : ℕ} {a b : ℤ} (fp : 0 < f) (no5 : ¬5∣f) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (prim : Primitive (grid ((e : ℤ)^2) a b))
      (inj : (grid ((e : ℤ)^2) a b).Injective2)
      (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
      (fixed : |normalizedCorner e (a+b)|=24/25)
      (w u : Fin 4 → G) (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ j, normZ (w j) = (e : ℤ)^2) →
      (∀ j, offset (w j) = directions a b j) →
      (∀ i, normZ (π i) = (i : ℕ)) → (∀ i j, idx i j ≤ 2*e.factorization i) →
      (∀ j, (u j).norm.natAbs = 1 ∧ w j = u j * columnWords π (fun i => e.factorization i) idx j) →
      ∀ s, let F := signBlock (endpointClass he fe idx 3) s
      ∃ (k : ℕ) (g x y : G), f=F*k ∧ 0<k ∧ normZ g=(F:ℤ)^2 ∧
        orientedRoot true (w 0)=g*x ∧ orientedRoot s.1 (w 1)=g*y ∧
        normZ x=(5*(k:ℤ))^2 ∧ normZ y=(5*(k:ℤ))^2 ∧
        IsCoprime g (star g) ∧ IsCoprime (star g) x ∧ IsCoprime (star g) y := by
  classical
  intro e he fe prim inj sq fixed w u π idx wn off norm bound words s F
  let label := endpointClass he fe idx 3
  let L : f.primeFactors ↪ e.primeFactors :=
    ⟨liftPrime he fe, fun _ _ h => Subtype.val_injective
      (congrArg (fun i : e.primeFactors => (i : ℕ)) h)⟩
  let T := Finset.univ.filter (fun i => label i=s)
  let r (i : e.primeFactors) := decide (idx i 0 ≠ 0)
  let c : Fin 4 → Bool := ![true,s.1,false,s.2]
  have np (i : f.primeFactors) : ¬ (i : ℕ) ∣ 5 := by
    obtain ⟨ip,pf,_⟩ := Nat.mem_primeFactors.mp i.property
    intro h
    exact no5 (((Nat.prime_dvd_prime_iff_eq ip (by decide : Nat.Prime 5)).mp h) ▸ pf)
  have ex (i : f.primeFactors) : e.factorization (L i) = f.factorization i := by
    change (5*f).factorization (i : ℕ)=f.factorization i
    rw [Nat.factorization_mul (by decide) fp.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (np i), zero_add]
  let q (i : e.primeFactors) : EFEComposite.PrimeRow :=
    ⟨side (r i) (π i), i, 2*e.factorization i, (Nat.mem_primeFactors.mp i.property).1,
      by
        have h := primitive_center_prime_mod_four (Nat.mem_primeFactors.mp i.property).1
          (Nat.mem_primeFactors.mp i.property).2.1 prim sq
        omega,
      by have h := BinaryDepthPhase.depth_pos he i; omega,
      by cases r i <;> simp [side,normZ_star,norm]⟩
  let rows := (T.map L).toList.map q
  let g := EFEComposite.aggregate rows
  have gprod : g = ∏ i ∈ T.map L, side (r i) (π i)^(2*e.factorization i) := by
    simp [g,rows,EFEComposite.aggregate,q,List.map_map,Finset.prod_map_toList,Function.comp_def]
  have gn : normZ g=(F:ℤ)^2 := by
    rw [EFEComposite.norm_aggregate]
    have P : EFEComposite.aggregateNorm rows = F^2 := by
      calc
        _ = ∏ i ∈ T.map L, (i : ℕ)^(2*e.factorization i) := by
          dsimp only [rows]
          rw [EFEComposite.aggregateNorm,List.map_map,Finset.prod_map_toList]
          rfl
        _ = ∏ i ∈ T, (i : ℕ)^(2*f.factorization i) := by
          rw [Finset.prod_map]
          exact Finset.prod_congr rfl (fun i _ => by rw [ex]; rfl)
        _ = F^2 := by
          change _ = (signBlock label s)^2
          rw [signBlock, ←Finset.prod_pow]
          exact Finset.prod_congr rfl (fun i _ => by rw [←pow_mul,Nat.mul_comm])
    rw [P,Nat.cast_pow]
  have gp : EFEComposite.Primitive g := by
    apply EFEComposite.aggregate_primitive
    apply List.pairwise_map.mpr
    exact (T.map L).nodup_toList.imp
      (fun ne eq => ne (Subtype.val_injective eq))
  have conjugates := Physical.Binary.cop_conj gp (EFEComposite.aggregate_odd rows)
  have fit (j) : |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j| := by
    rw [← abs_offset_unit_mul (words j).1, ← (words j).2, off]
  have den : offsetDens e a b 2 = (5:ℕ)^2 :=
    EdgeBinaryDenominator.den_of_24_25 (by simpa [directions] using fixed)
  have depth (i : f.primeFactors) (im : i ∈ T) (j : Fin 4) (ne : j ≠ 2) :
      onSide (r (L i)) (c j) (e.factorization (L i)) (idx (L i) j) = 2*e.factorization (L i) := by
    have tag : label i = s := (Finset.mem_filter.mp im).2
    have ends := (EdgeBinaryDenominator.complementary_indices_at_edge he prim inj sq den
      π idx norm bound fit (L i) (np i)).2
    have kp := BinaryDepthPhase.depth_pos he (L i)
    have hd : c j = decide (decide (idx (L i) 0=0) = decide (idx (L i) j=0)) := by
      fin_cases j
      · simp [c]
      · exact (congrArg Prod.fst tag).symm
      · exact (ne rfl).elim
      · exact (congrArg Prod.snd tag).symm
    rw [hd]
    exact aligned_corner_depth kp (ends 0 (by decide)) (ends j ne)
  have D (j : Fin 4) (ne : j ≠ 2) : g ∣ side (c j) (w j) := by
    let W := columnWords π (fun i => e.factorization i) idx
    have Wprod : side (c j) (W j) = ∏ i : e.primeFactors,
        TwoPrimeCenter.block (side (r i) (π i)) (e.factorization i)
          (onSide (r i) (c j) (e.factorization i) (idx i j)) := by
      calc
        _ = ∏ i : e.primeFactors, side (c j)
            (TwoPrimeCenter.block (π i) (e.factorization i) (idx i j)) := by
          cases c j <;> simp [W,side,columnWords,star_prod]
        _ = _ := Finset.prod_congr rfl (fun i _ => side_block_formula _ _ _ (bound i j))
    have dw : g ∣ side (c j) (W j) := by
      rw [gprod,Wprod]
      refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ ?_) (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _))
      intro l lm
      obtain ⟨i,im,rfl⟩ := Finset.mem_map.mp lm
      rw [depth i im j ne]
      exact dvd_mul_right _ _
    rw [(words j).2]
    cases b : c j
    · change g ∣ star (u j * W j)
      rw [star_mul]
      exact dvd_mul_of_dvd_left (by simpa [side,b] using dw) _
    · change g ∣ u j * W j
      exact dvd_mul_of_dvd_right (by simpa [side,b] using dw) _
  have E (j : Fin 4) (ne : j ≠ 2) : g ∣ orientedRoot (c j) (w j) := by
    have h := D j ne
    cases b : c j
    · change g ∣ gaussianI*star (w j)
      exact dvd_mul_of_dvd_right (by simpa [side,b] using h) _
    · change g ∣ w j
      simpa [side,b] using h
  obtain ⟨x,hx⟩ := E 0 (by decide)
  obtain ⟨y,hy⟩ := E 1 (by decide)
  have ex0 : orientedRoot true (w 0)=g*x := hx
  have ex1 : orientedRoot s.1 (w 1)=g*y := hy
  obtain ⟨k,kp,fk,co⟩ := block_coprime_remainder fp no5 label s
  change f=F*k at fk
  change F.Coprime (5*k) at co
  have Fp : 0<F := by
    by_contra! h
    rw [show F=0 by omega,zero_mul] at fk
    exact fp.ne' fk
  have n0 : (F:ℤ)^2≠0 := by positivity
  have quotient {z : G} {j : Fin 4} {b : Bool} (ez : orientedRoot b (w j)=g*z) :
      normZ z=(5*(k:ℤ))^2 := by
    have hz := congrArg normZ ez
    rw [oriented_root_norm,wn,normZ_mul,gn] at hz
    have ce : (e:ℤ)=5*(F:ℤ)*(k:ℤ) := by
      dsimp [e]
      rw [fk]
      push_cast
      ring
    rw [ce] at hz
    apply mul_left_cancel₀ n0
    linear_combination -hz
  have qx := quotient ex0
  have qy := quotient ex1
  have qc {z : G} (nz : normZ z=(5*(k:ℤ))^2) : IsCoprime (star g) z := by
    apply Physical.Binary.cop_gauss
    rw [normZ_star,gn,nz,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul]
    exact (co.pow_left 2).pow_right 2
  exact ⟨k,g,x,y,fk,kp,gn,ex0,ex1,qx,qy,conjugates,qc qx,qc qy⟩

#print axioms corner_quotients_of_physical_block

end MagicSquareCenter.EdgeBinaryQuartic
