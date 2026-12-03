import MagicSquareResearch.ThreePrimeCubedContentCertificate

/-! Legal index symmetries preserve the same four physical pairs. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical ContentCensus MagicSquareCenter
open Physical.Binary.ThreeBlock

def flipColumns (I : Indices) (f : Fin 4 → Bool) : Indices := fun j i =>
  if f j then 2*exponents i-I j i else I j i

theorem flipColumns_range {I : Indices} (range : InRange I) (f : Fin 4 → Bool) :
    InRange (flipColumns I f) := by
  intro j i
  cases h : f j <;> simp [flipColumns,h,range j i]

theorem flipColumns_word (D : PrimeWords) {I : Indices} (range : InRange I)
    (f : Fin 4 → Bool) (j : Fin 4) :
    words D (flipColumns I f) j = conjugate (f j) (words D I j) := by
  let B (i : Fin 3) := block (generators D i) (2*exponents i) (I j i)
  have E (i : Fin 3) :
      block (generators D i) (2*exponents i) (flipColumns I f j i) = conjugate (f j) (B i) :=
    (conjugate_block (f j) _ (range j i)).symm
  unfold words fullWord
  rw [E,E,E]
  cases h : f j <;> simp [conjugate,h,B,star_mul] <;> ring

theorem flipColumns_fits {D : PrimeWords} {I : Indices} (range : InRange I)
    (f : Fin 4 → Bool) {x y : ℤ} (fit : Fits (words D I) x y) :
    Fits (words D (flipColumns I f)) x y := by
  have E (j : Fin 4) : |offset (words D (flipColumns I f) j)| = |offset (words D I j)| := by
    rw [flipColumns_word D range f j]
    cases h : f j <;> simp [conjugate,h,offset,←star_pow,Zsqrtd.im_star]
  unfold Fits at *
  simpa only [E] using fit

theorem flipColumns_balanced {I : Indices} (range : InRange I) (f : Fin 4 → Bool)
    (j : Fin 4) (i : Fin 3) :
    flipColumns I f j i = exponents i ↔ I j i = exponents i := by
  have h := range j i
  unfold flipColumns
  split <;> omega

/-- Normalize the cubed row to a single 1 or 2. All balanced entries
stay in their original positions in the two simple rows. -/
theorem normalize_first {D : PrimeWords} {I : Indices} (range : InRange I)
    {x y : ℤ} (fit : Fits (words D I) x y)
    (unique : AtMostOne (fun j => 0<I j 0 ∧ I j 0<2*exponents 0))
    (m : Fin 4) (middle : I m 0 = 1 ∨ I m 0 = 2 ∨ I m 0 = 4 ∨ I m 0 = 5) :
    ∃ J : Indices, InRange J ∧ Fits (words D J) x y ∧
      (J m 0=1 ∨ J m 0=2) ∧ (∀ j, j≠m → J j 0=0) ∧
      (∀ j i, J j i=exponents i ↔ I j i=exponents i) := by
  let f (j : Fin 4) : Bool := if j=m then decide (3<I j 0) else decide (I j 0=6)
  refine ⟨flipColumns I f,flipColumns_range range f,flipColumns_fits range f fit,?_,?_,
    flipColumns_balanced range f⟩
  · have C : 2*exponents 0=6 := rfl
    simp only [flipColumns,f,if_pos rfl,decide_eq_true_eq,C]
    split <;> omega
  · intro j ne
    have H : I j 0 ≤ 6 := range j 0
    have E : I j 0=0 ∨ I j 0=6 := by
      by_contra! h
      exact ne (unique j m (by change 0<I j 0 ∧ I j 0<6; omega)
        (by change 0<I m 0 ∧ I m 0<6; omega))
    have C : 2*exponents 0=6 := rfl
    rcases E with h|h <;> simp [flipColumns,f,ne,h,C]

private theorem swapPair {a b x y : ℤ} (h : SamePair a b x y) : SamePair b a x y := by
  rcases h with ⟨A,B⟩|⟨A,B⟩
  · exact Or.inr ⟨B,A⟩
  · exact Or.inl ⟨B,A⟩

def swapColumns (I : Indices) (corner : Bool) : Indices := fun j =>
  I ((if corner then ![1,0,2,3] else ![0,1,3,2]) j)

theorem swapColumns_fits {D : PrimeWords} {I : Indices} {x y : ℤ}
    (fit : Fits (words D I) x y) (corner : Bool) :
    Fits (words D (swapColumns I corner)) x y := by
  cases corner
  · exact ⟨fit.1,swapPair fit.2⟩
  · exact ⟨swapPair fit.1,fit.2⟩

def exchangeLower (D : PrimeWords) : PrimeWords :=
  ⟨D.p,D.r,D.q,D.a,D.c,D.b,D.hp,D.hr,D.hq,D.pr,D.pq,D.qr.symm,D.p4,D.r4,D.q4,D.na,D.nc,D.nb⟩

def exchangeLowerIndices (I : Indices) : Indices := fun j i =>
  I j (![0,2,1] i)

theorem exchangeLower_fits {D : PrimeWords} {I : Indices} {x y : ℤ}
    (fit : Fits (words D I) x y) : Fits (words (exchangeLower D) (exchangeLowerIndices I)) x y := by
  have E : words (exchangeLower D) (exchangeLowerIndices I) = words D I := by
    funext j
    change block D.a 6 (I j 0)*block D.c 2 (I j 2)*block D.b 2 (I j 1) =
      block D.a 6 (I j 0)*block D.b 2 (I j 1)*block D.c 2 (I j 2)
    ac_rfl
  rwa [E]

def flipLower (D : PrimeWords) (second : Bool) : PrimeWords :=
  if second then {D with c:=star D.c, nc:=(normZ_star _).trans D.nc}
  else {D with b:=star D.b, nb:=(normZ_star _).trans D.nb}

def flipLowerIndices (I : Indices) (second : Bool) : Indices := fun j i =>
  if i=(if second then 2 else 1) then 2-I j i else I j i

private theorem flipBlock (z : G) {k : ℕ} (h : k≤2) : block (star z) 2 (2-k)=block z 2 k := by
  simp [block,Nat.sub_sub_self h,mul_comm]

theorem flipLower_fits {D : PrimeWords} {I : Indices} (range : InRange I) {x y : ℤ}
    (fit : Fits (words D I) x y) (second : Bool) :
    Fits (words (flipLower D second) (flipLowerIndices I second)) x y := by
  have E : words (flipLower D second) (flipLowerIndices I second) = words D I := by
    funext j
    cases second
    · change block D.a 6 (I j 0)*block (star D.b) 2 (2-I j 1)*block D.c 2 (I j 2) = _
      rw [flipBlock D.b (show I j 1≤2 from range j 1)] <;> rfl
    · change block D.a 6 (I j 0)*block D.b 2 (I j 1)*block (star D.c) 2 (2-I j 2) = _
      rw [flipBlock D.c (show I j 2≤2 from range j 2)] <;> rfl
  rwa [E]

/-- A repeated index column would give a repeated absolute offset on the board. -/
theorem indices_injective {D : PrimeWords} {I : Indices} {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (words D I) x y) :
    Function.Injective I := by
  intro i j eq
  have inj := (MagicNumbers.magnitudes_of_fits distinct fit).2
  exact inj (congrArg (fun t => |offset (fullWord (generators D) exponents t)|) eq)

#print axioms swapColumns_fits
#print axioms exchangeLower_fits
#print axioms flipLower_fits
#print axioms indices_injective

#print axioms flipColumns_fits
#print axioms normalize_first
end ThreePrimeResidual.CubedContent
