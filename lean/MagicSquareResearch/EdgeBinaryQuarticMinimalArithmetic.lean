import MagicSquareResearch.EdgeBinaryQuarticMinimalSupport
import MagicSquareResearch.EdgeMinimalFirstBit

/-! The two first-bit divisibilities exclude minimal support at every scale. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual

private theorem large_divisor {f d : ℕ} (dp : 1 < d) (df : d∣f)
    (primes : ∀ p : ℕ, p.Prime → p∣f → p%8=1) : 17≤d := by
  let p := d.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣d := Nat.minFac_dvd _
  have p8 := primes p pp (pd.trans df)
  have lo : 17≤p := by
    by_contra! hs
    have ep : p=9 := by have := pp.two_le; omega
    exact (by decide : ¬Nat.Prime 9) (ep ▸ pp)
  exact lo.trans (Nat.le_of_dvd (by omega) pd)

/-- The chosen primitive cofactor of every original word decomposition
has at least five distinct primes. Four primes would allocate both full
fibre squares to single factors and force the cofactor to be at most 100. -/
theorem ScaleClassFactorization.cofactor_has_five_primes {e : ℕ} {a b : ℤ}
    {d : Bool} {W : Fin 4 → G} (T : ScaleClassFactorization e a b d W) :
    5≤T.f.primeFactors.card := by
  have lo := Fintype.card_le_of_surjective _ T.blocks.1
  have atLeast : 4≤T.f.primeFactors.card := by simpa using lo
  by_contra! h
  have card : T.f.primeFactors.card=4 := by omega
  obtain ⟨t,y,R,S,U,sa,sb,sc,lift,et,es,eu,ea,eb,ec,prod,bs,cu,big,cop,bit⟩ :=
    primitive_signed_quartic_lift T.fp T.edge T.primitive T.distinct T.square
      T.words T.units T.generators T.idx T.norm T.offset T.generator_norm T.bound T.factor
  let X : Fin 4 → ℕ := ![R.den,R.num.natAbs,S.num.natAbs/2,U.num.natAbs/2]
  let m := R.den*R.num.natAbs
  let n := (S.num.natAbs/2)*(U.num.natAbs/2)
  change T.f=m*n at prod
  have Xprod : (∏ j, X j)=T.f := by
    rw [Fin.prod_univ_four,prod]
    change R.den*R.num.natAbs*(S.num.natAbs/2)*(U.num.natAbs/2)=m*n
    dsimp [m,n]
    ring
  have one := one_prime_blocks_of_card_four T.fp X big Xprod cop card
  obtain ⟨_,_,hM,hN⟩ :=
    first_bit_allocations_of_minimal_support T.fp T.edge T.primitive T.distinct T.square
      T.words T.units T.generators T.idx T.norm T.offset T.generator_norm T.bound T.factor
      t y R S U sa sb sc lift et es eu ea eb ec prod bs cu T.blocks.1
      (fun i => (bit i).1.mp) (fun i => (bit i).2.mp) ⟨one 0,one 1,one 2,one 3⟩
  have cap := height_le_of_pair_bounds T.fp prod hM hN
  have fixed : |normalizedCorner (5*T.f) (T.A+T.B)|=24/25 := by
    have f0 : (T.f:ℚ)≠0 := by exact_mod_cast T.fp.ne'
    rw [normalizedCorner,T.edge]
    push_cast
    rw [show 24*(T.f:ℚ)^2/(5*T.f)^2=24/25 by field_simp [f0]; ring,abs_of_pos (by norm_num)]
  have pair : EdgePole.EdgePair T.A T.B (T.A+T.B) (T.A-T.B) := Or.inl ⟨rfl,rfl⟩
  have primes := (EdgePole.primitive_fifth_support T.fp T.primitive T.square pair fixed).1
  have mp : 1 < m := by
    have b := big (0:Fin 4)
    have c := big (1:Fin 4)
    change 1<R.den at b
    change 1<R.num.natAbs at c
    exact b.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have np : 1 < n := by
    have b := big (2:Fin 4)
    have c := big (3:Fin 4)
    change 1<S.num.natAbs/2 at b
    change 1<U.num.natAbs/2 at c
    exact b.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have bm : 17 ≤ m := large_divisor mp (prod ▸ dvd_mul_right m n) primes
  have bn : 17 ≤ n := large_divisor np (prod ▸ dvd_mul_left n m) primes
  have low : 289≤T.f := prod ▸ Nat.mul_le_mul bm bn
  omega

/-- At every scale the original center has at least six split primes. -/
theorem ScaleClassFactorization.six_split_primes {e : ℕ} {a b : ℤ}
    {d : Bool} {W : Fin 4 → G} (T : ScaleClassFactorization e a b d W) :
    6≤(splitPrimeFactors e).toFinset.card := by
  have ep : 0<5*T.f := Nat.mul_pos (by decide) T.fp
  have he : 0<e := T.root ▸ Nat.mul_pos T.scale_pos ep
  have C : PrimitiveCenter (5*T.f) :=
    ⟨T.A,T.B,ep,T.distinct,T.square,T.primitive⟩
  have D : 5*T.f∣e := ⟨T.scale,T.root.trans (Nat.mul_comm ..)⟩
  have S := split_support_of_primitive he D C
  have nf : 5 ∉ T.f.primeFactors := by
    intro m
    have P := (Nat.mem_primeFactors.mp m).2.1
    have pos := Nat.prime_five.factorization_pos_of_dvd T.fp.ne' P
    have depth := T.five_depth
    rw [Nat.factorization_mul (by decide) T.fp.ne',Finsupp.add_apply,Nat.prime_five.factorization_self] at depth
    omega
  have one : (5:ℕ).primeFactors = {5} := Nat.prime_five.primeFactors
  have low := T.cofactor_has_five_primes
  have lower : 6≤(5*T.f).primeFactors.card := by
    rw [Nat.primeFactors_mul (by decide) T.fp.ne',one,Finset.singleton_union,Finset.card_insert_of_notMem nf]
    omega
  exact lower.trans (Finset.card_le_card S)

theorem six_split_primes_all_scales_of_24_25 {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (d : Bool) (fixed : |normalizedCorner e (directions a b (edgeIndex d))|=24/25) :
    6≤(splitPrimeFactors e).toFinset.card := by
  obtain ⟨_,_,_,⟨T⟩⟩ := exists_four_classes_all_scales he inj sq d fixed
  exact T.six_split_primes

#print axioms ScaleClassFactorization.cofactor_has_five_primes
#print axioms six_split_primes_all_scales_of_24_25

end MagicSquareCenter.EdgeBinaryQuartic
