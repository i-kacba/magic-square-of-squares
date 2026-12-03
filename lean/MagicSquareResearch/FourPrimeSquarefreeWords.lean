import MagicSquareResearch.ThreeBlockBinaryWords
import MagicSquareResearch.GlobalQuartetExtremal

/-! Four-row Gaussian signatures for a squarefree center root with four prime factors. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter MagicSquares.Witness

abbrev Col := Fin 4 → Digit
abbrev Signature := Fin 4 → Col

structure Support (e : ℕ) (p : Fin 4 → ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  different : Function.Injective p
  center : e = ∏ i, p i

theorem Support.dvd {e p} (H : Support e p) (i) : p i ∣ e :=
  H.center ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i)

theorem Support.pos {e p} (H : Support e p) : 0<e :=
  H.center ▸ Finset.prod_pos (fun i _ => (H.prime i).pos)

structure Factors (p : Fin 4 → ℕ) (a : Fin 4 → G) : Prop where
  norm : ∀ i, normZ (a i) = p i
  odd : ∀ i, p i % 2 = 1

def word (a : Fin 4 → G) (v : Col) := ∏ i, part (a i) (v i)

def Aligned (a : Fin 4 → G) (M : Signature) (x y : ℤ) := ∀ j,
  |offset (word a (M j))| = |directions x y j|

theorem Aligned.fits {a M x y} (S : Aligned a M x y) : Fits (fun j => word a (M j)) x y :=
  ⟨Or.inl ⟨S 0,S 1⟩,Or.inl ⟨S 2,S 3⟩⟩

theorem word_norm {e p a} (H : Support e p) (A : Factors p a) (v : Col) :
    normZ (word a v) = (e:ℤ)^2 := by
  simp only [word, H.center,Fin.prod_univ_four,normZ_mul,part_norm,A.norm,Nat.cast_mul,mul_pow]

theorem flip_word (a : Fin 4 → G) (v : Col) :
    word a (fun i => complement (v i)) = star (word a v) := by
  have eq (z : G) (d : Digit) : part z (complement d)=star (part z d) := by
    fin_cases d <;> simp [part,complement,star_mul,star_pow]
  simp only [word,Fin.prod_univ_four,eq,star_mul]
  ac_rfl

set_option maxHeartbeats 800000 in
/-- Each column is a product of the same four generators, indexed by
corner, corner, edge, edge in the physical layout. -/
theorem grid_words {e p} (H : Support e p) {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) :
    ∃ (a : Fin 4 → G) (M : Signature), Factors p a ∧ Aligned a M x y := by
  have split i := primitive_center_prime_mod_four (H.prime i) (H.dvd i) prim sq
  choose a ha using fun i => GlobalQuartet.gaussian_factor_exists (p i) (H.prime i) (split i)
  let L : List NormBlock := [(a 0,2),(a 1,2),(a 2,2),(a 3,2)]
  have notPow {i j : Fin 4} (ne : i≠j) : ¬p i ∣ p j ^ 2 := by
    intro d
    exact ne (H.different ((Nat.prime_dvd_prime_iff_eq (H.prime i) (H.prime j)).mp
      ((H.prime i).dvd_of_dvd_pow d)))
  have splitL : splitBlocks L := by
    simp only [L,splitBlocks,blockNorm,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,ha]
    refine ⟨H.prime 0,fun d => ?_,H.prime 1,fun d => ?_,H.prime 2,notPow (by decide),
      H.prime 3,(H.prime 3).not_dvd_one,trivial⟩
    · rcases (H.prime 0).dvd_mul.mp d with l|r
      · exact notPow (by decide) l
      · exact ((H.prime 0).dvd_mul.mp r).elim (notPow (by decide)) (notPow (by decide))
    · exact ((H.prime 1).dvd_mul.mp d).elim (notPow (by decide)) (notPow (by decide))
  have N : blockNorm L=e^2 := by simp [L,blockNorm,ha,H.center,Fin.prod_univ_four,mul_pow,mul_assoc]
  have partBlock (z : G) (d : Digit) : part z d = block z 2 d := by
    fin_cases d <;> simp [part,block]
  have col (j : Fin 4) : ∃ v : Col, |offset (word a v)| = |directions x y j| := by
    obtain ⟨⟨_,u,hu⟩,⟨_,v,hv⟩⟩ := PrimeSlopes.integer_grid_pair sq j
    obtain ⟨w,mem,mag⟩ := offset_mem_gaussian_products splitL N hu.symm hv.symm
    simp only [L,gaussianProducts,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_singleton] at mem
    obtain ⟨b,hb,_,⟨c,hc,_,⟨d,hd,_,⟨f,hf,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := mem
    let B : Digit := ⟨b,hb⟩
    let C : Digit := ⟨c,hc⟩
    let D : Digit := ⟨d,hd⟩
    let F : Digit := ⟨f,hf⟩
    refine ⟨![B,C,D,F],?_⟩
    rw [word,Fin.prod_univ_four]
    change |offset (part (a 0) B * part (a 1) C * part (a 2) D * part (a 3) F)| = _
    simpa only [partBlock,block,offset,pow_two,Int.natCast_natAbs,mul_one,mul_assoc,B,C,D,F] using
      congrArg (fun z : ℕ => (z:ℤ)) mag
  choose M S using col
  refine ⟨a,M,⟨fun i => ?_,fun i => by have := split i; omega⟩,S⟩
  rw [normZ_eq,←GaussianInt.abs_natCast_norm,ha]

/-- Independently conjugated prime powers have a primitive Gaussian product. -/
theorem monomial_primitive {e p a} (H : Support e p) (A : Factors p a)
    (s : Fin 4 → Bool) (n : Fin 4 → ℕ) :
    EFEComposite.Primitive (∏ i, (side (s i) (a i))^(n i)) := by
  let f (i : Fin 4) := (side (s i) (a i))^(n i)
  have N i : normZ (f i) = (p i:ℤ)^n i := by simp only [f,normZ_pow,side_norm,A.norm]
  have P i : EFEComposite.Primitive (f i) := FullPrime.primitive_gaussian_power (H.prime i)
    (A.odd i) ((side_norm ..).trans (A.norm i)) (n i)
  have C (i j : Fin 4) (ne : i≠j) : (p i ^ n i).Coprime (p j ^ n j) :=
    Nat.coprime_pow_primes _ _ (H.prime i) (H.prime j) (fun h => ne (H.different h))
  change EFEComposite.Primitive (∏ i, f i)
  rw [Fin.prod_univ_four]
  apply EFEComposite.primitive_mul (EFEComposite.primitive_mul (EFEComposite.primitive_mul (P 0) (P 1) ?_) (P 2) ?_) (P 3)
  all_goals simp only [normZ_mul,N,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  · exact ((C 0 3 (by decide)).mul_left (C 1 3 (by decide))).mul_left (C 2 3 (by decide))
  · exact C 0 1 (by decide)
  · exact (C 0 2 (by decide)).mul_left (C 1 2 (by decide))

#print axioms grid_words
#print axioms monomial_primitive
end ThreePrimeResidual.Physical.Binary.FourPrime
