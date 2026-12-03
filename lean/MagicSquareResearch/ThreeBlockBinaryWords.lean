import MagicSquareResearch.ThreeBlockBinarySupport

/-! Unrestricted Gaussian indices of the actual four opposite pairs at three prime powers. -/
namespace ThreePrimeResidual.Physical.Binary.ThreeBlock
open MagicSquareCenter MagicSquares.Witness

abbrev Indices := Fin 4 → Fin 3 → ℕ

def fullWord (a : Fin 3 → G) (k I : Fin 3 → ℕ) :=
  block (a 0) (2*k 0) (I 0) * block (a 1) (2*k 1) (I 1) * block (a 2) (2*k 2) (I 2)

def Represents (a : Fin 3 → G) (k : Fin 3 → ℕ) (I : Indices) (x y : ℤ) := ∀ j,
  |offset (fullWord a k (I j))| = |directions x y j|

def LocalBinary (k : Fin 3 → ℕ) (I : Indices) := ∀ j i,
  I j i = 0 ∨ I j i = k i ∨ I j i = 2*k i

/-- All four opposite pairs use the same generator over each of the three primes. -/
theorem physical_indices {e p k} (H : Powers e p k) {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) :
    ∃ (a : Fin 3 → G) (I : Indices), (∀ i, normZ (a i) = p i) ∧
      (∀ j i, I j i ≤ 2*k i) ∧ Represents a k I x y := by
  have gen i := GlobalQuartet.gaussian_factor_exists (p i) (H.prime i)
    (primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq)
  choose a ha using gen
  let L : List NormBlock := [(a 0,2*k 0),(a 1,2*k 1),(a 2,2*k 2)]
  have notPow {i j : Fin 3} (ne : i≠j) : ¬p i ∣ p j ^ (2*k j) := by
    intro d
    exact ne (H.different ((Nat.prime_dvd_prime_iff_eq (H.prime i) (H.prime j)).mp
      ((H.prime i).dvd_of_dvd_pow d)))
  have split : splitBlocks L := by
    simp only [L,splitBlocks,blockNorm,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,ha]
    exact ⟨H.prime 0,fun d => ((H.prime 0).dvd_mul.mp d).elim (notPow (by decide)) (notPow (by decide)),
      H.prime 1,notPow (by decide),H.prime 2,(H.prime 2).not_dvd_one,trivial⟩
  have N : blockNorm L=e^2 := by simp [L,blockNorm,ha,H.center,mul_pow, mul_comm 2, pow_mul, mul_assoc]
  have col (j : Fin 4) : ∃ t : Fin 3 → ℕ, (∀ i, t i ≤ 2*k i) ∧
      |offset (fullWord a k t)| = |directions x y j| := by
    obtain ⟨⟨_,u,hu⟩,⟨_,v,hv⟩⟩ := PrimeSlopes.integer_grid_pair sq j
    obtain ⟨w,mem,mag⟩ := offset_mem_gaussian_products split N hu.symm hv.symm
    simp only [L,gaussianProducts,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_singleton] at mem
    obtain ⟨l,hl,_,⟨m,hm,_,⟨n,hn,_,rfl,rfl⟩,rfl⟩,rfl⟩ := mem
    refine ⟨![l,m,n],?_,?_⟩
    · intro i
      fin_cases i <;> simpa using Nat.le_of_lt_succ (by first | exact hl | exact hm | exact hn)
    · change |offset (block (a 0) (2*k 0) l * block (a 1) (2*k 1) m * block (a 2) (2*k 2) n)| = _
      simpa only [block,offset,pow_two,Int.natCast_natAbs,mul_one,mul_assoc] using
        congrArg (fun z : ℕ => (z:ℤ)) mag
  choose I bound mag using col
  refine ⟨a,I,fun i => ?_,bound,mag⟩
  rw [normZ_eq,←GaussianInt.abs_natCast_norm,ha]

/-- At the three allowed exponents a whole prime power is one Gaussian block. -/
theorem compress {a : Fin 3 → G} {k : Fin 3 → ℕ} {I : Indices} {x y : ℤ}
    (pos : ∀ i, 0<k i) (bin : LocalBinary k I) (S : Represents a k I x y) :
    ∃ M : Matrix3, Aligned (fun i => a i ^ k i) M x y := by
  let M : Matrix3 := fun j i => if I j i=0 then 0 else if I j i=k i then 1 else 2
  have entry (j i) : part (a i ^ k i) (M j i) = block (a i) (2*k i) (I j i) := by
    have kn := pos i
    rcases bin j i with z|b|t
    · simp [M,z,part,block,star_pow,←pow_mul,Nat.mul_comm]
    · simp [M,b,kn.ne',part,block,show 2*k i-k i=k i by omega,star_pow]
    · simp [M,t,part,block,kn.ne',←pow_mul,Nat.mul_comm]
  exact ⟨M,fun j => by simpa only [value,entry,fullWord] using S j⟩

theorem powered_blocks {e p k} (H : Powers e p k) {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} (N : ∀ i, normZ (a i) = p i) : Blocks (fun i => a i ^ k i) := by
  have odd (i) : p i % 2 = 1 := by
    have := primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
    omega
  constructor
  · intro i
    exact FullPrime.primitive_gaussian_power (H.prime i) (odd i) (N i) (k i)
  · intro i
    rw [normZ_pow,N]
    have h : Odd (p i : ℤ) := by exact_mod_cast Nat.odd_iff.mpr (odd i)
    exact h.pow
  · intro i
    rw [normZ_pow,N]
    exact one_lt_pow₀ (by exact_mod_cast (H.prime i).one_lt) (H.positive i).ne'
  · intro i j ne
    have cop := (Nat.coprime_primes (H.prime i) (H.prime j)).mpr (fun eq => ne (H.different eq))
    simpa [normZ_pow,N,Int.natAbs_pow] using (cop.pow_left (k i)).pow_right (k j)

#print axioms physical_indices
#print axioms compress
#print axioms powered_blocks
end ThreePrimeResidual.Physical.Binary.ThreeBlock
