import MagicSquareResearch.EdgeBinaryQuarticCornerQuotients

/-! Common Gaussian divisors of the two corners across a whole first-bit fibre. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual

/-- All cofactor-prime powers with the given first endpoint bit. -/
def firstBitBlock {f : ℕ} (label : f.primeFactors → Bool × Bool) (b : Bool) : ℕ :=
  signBlock label (b,false) * signBlock label (b,true)

theorem first_bit_block_product {f : ℕ} (fp : 0 < f)
    (label : f.primeFactors → Bool × Bool) (b : Bool) :
    firstBitBlock label b * firstBitBlock label (!b) = f := by
  have P := sign_block_product fp label
  rw [Fintype.prod_prod_type] at P
  simp only [Fintype.prod_bool] at P
  cases b <;> simpa only [firstBitBlock, Bool.not_false, Bool.not_true, mul_left_comm, mul_comm] using P

theorem first_bit_blocks_coprime {f : ℕ} (fp : 0 < f)
    (label : f.primeFactors → Bool × Bool) (b : Bool) :
    (firstBitBlock label b).Coprime (firstBitBlock label (!b)) := by
  have C := sign_blocks_pairwise fp label
  have each (s t : Bool) :
      (signBlock label (b,s)).Coprime (signBlock label (!b,t)) := by
    apply C
    intro h
    have H := congrArg Prod.fst h
    cases b <;> cases H
  exact ((each false false).mul_right (each false true)).mul_left
    ((each true false).mul_right (each true true))

theorem prime_dvd_first_bit_block {f p : ℕ} (fp : 0 < f) (pp : p.Prime)
    (label : f.primeFactors → Bool × Bool) (b : Bool) :
    p ∣ firstBitBlock label b ↔
      ∃ i : f.primeFactors, (i : ℕ) = p ∧ (label i).1 = b := by
  unfold firstBitBlock
  rw [pp.dvd_mul, prime_dvd_sign_block fp pp, prime_dvd_sign_block fp pp]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩) <;> exact ⟨i, hi, congrArg Prod.fst h⟩
  · rintro ⟨i, hi, h⟩
    cases hs : (label i).2
    · exact Or.inl ⟨i, hi, Prod.ext h hs⟩
    · exact Or.inr ⟨i, hi, Prod.ext h hs⟩

private theorem coprime_gaussian_norms {M N : ℕ} {a b : G}
    (na : normZ a = (M : ℤ)^2) (nb : normZ b = (N : ℤ)^2)
    (co : M.Coprime N) : IsCoprime a b := by
  apply Physical.Binary.cop_gauss
  rw [na, nb, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
  exact (co.pow_left 2).pow_right 2

/-- The two classes in a first-bit fibre agree on the orientations of
both corners. Their Gaussian divisors multiply, leaving the full factor
of five in the norm of the quotients. -/
theorem corner_quotients_of_first_bit {f : ℕ} {a b : ℤ} (fp : 0 < f) (no5 : ¬5 ∣ f) :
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
      ∀ bit, let F := firstBitBlock (endpointClass he fe idx 3) bit
      let k := firstBitBlock (endpointClass he fe idx 3) (!bit)
      ∃ g x y : G, f=F*k ∧ normZ g=(F:ℤ)^2 ∧
        w 0=g*x ∧ orientedRoot bit (w 1)=g*y ∧
        normZ x=(5*(k:ℤ))^2 ∧ normZ y=(5*(k:ℤ))^2 ∧
        IsCoprime g (star g) ∧ IsCoprime (star g) x := by
  classical
  intro e he fe prim inj sq fixed w u π idx wn off norm bound words bit F k
  let label := endpointClass he fe idx 3
  have Q (s : Bool) := corner_quotients_of_physical_block fp no5 prim inj sq fixed
    w u π idx wn off norm bound words (bit,s)
  obtain ⟨_, g0, x0, y0, _, _, n0, hx0, hy0, _, _, c0, _, _⟩ := Q false
  obtain ⟨_, g1, x1, y1, _, _, n1, hx1, hy1, _, _, c1, _, _⟩ := Q true
  change normZ g0=(signBlock label (bit,false):ℤ)^2 at n0
  change normZ g1=(signBlock label (bit,true):ℤ)^2 at n1
  change w 0=g0*x0 at hx0
  change w 0=g1*x1 at hx1
  change orientedRoot bit (w 1)=g0*y0 at hy0
  change orientedRoot bit (w 1)=g1*y1 at hy1
  have blocks := sign_blocks_pairwise fp label
    (show (bit,false) ≠ (bit,true) from fun h => Bool.false_ne_true (congrArg Prod.snd h))
  have C := coprime_gaussian_norms n0 n1 blocks
  let g := g0*g1
  obtain ⟨x, hx⟩ := C.mul_dvd (show g0 ∣ w 0 from ⟨x0,hx0⟩) ⟨x1,hx1⟩
  obtain ⟨y, hy⟩ := C.mul_dvd (show g0 ∣ orientedRoot bit (w 1) from ⟨y0,hy0⟩) ⟨y1,hy1⟩
  have gn : normZ g=(F:ℤ)^2 := by
    rw [show g=g0*g1 from rfl, normZ_mul, n0, n1]
    simp only [F,label,firstBitBlock,Nat.cast_mul,mul_pow]
  have fk : f=F*k := (first_bit_block_product fp label bit).symm
  have fn : (F:ℤ)^2≠0 := by
    have pos : 0<F := Nat.pos_of_ne_zero (fun z => fp.ne' (by simp [fk,z]))
    positivity
  have quotient {z : G} {j : Fin 4} {c : Bool} (ez : orientedRoot c (w j)=g*z) :
      normZ z=(5*(k:ℤ))^2 := by
    have hz := congrArg normZ ez
    rw [oriented_root_norm,wn,normZ_mul,gn] at hz
    have ce : (e:ℤ)=5*(F:ℤ)*(k:ℤ) := by
      dsimp [e]
      conv_lhs => rw [fk]
      push_cast
      ring
    rw [ce] at hz
    apply mul_left_cancel₀ fn
    linear_combination -hz
  have nx := quotient (c:=true) hx
  have ny := quotient hy
  have cg : IsCoprime g (star g) := by
    rw [show g=g0*g1 from rfl,star_mul,mul_comm (star g1) (star g0)]
    exact (c0.mul_right (coprime_gaussian_norms n0 ((normZ_star g1).trans n1) blocks)).mul_left
      ((coprime_gaussian_norms n1 ((normZ_star g0).trans n0) blocks.symm).mul_right c1)
  have no : F.Coprime 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr
    (fun h => no5 (h.trans ⟨k,fk⟩))).symm
  have cx : IsCoprime (star g) x := by
    apply coprime_gaussian_norms ((normZ_star g).trans gn) nx
    exact no.mul_right (first_bit_blocks_coprime fp label bit)
  exact ⟨g,x,y,fk,gn,hx,hy,nx,ny,cg,cx⟩

#print axioms first_bit_block_product
#print axioms first_bit_blocks_coprime
#print axioms prime_dvd_first_bit_block
#print axioms corner_quotients_of_first_bit

end MagicSquareCenter.EdgeBinaryQuartic
