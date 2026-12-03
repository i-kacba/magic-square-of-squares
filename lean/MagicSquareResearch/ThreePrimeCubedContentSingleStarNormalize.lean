import MagicSquareResearch.ThreePrimeCubedContentCoupledRemaining

/-! Transport the multiset of simple primes and the number of balanced
simple rows through the physical cubed-prime catalogue. -/
namespace ThreePrimeResidual.CubedContent.SingleStar
open StageTwo Physical MagicSquareCenter Geometry
open Physical.Binary.ThreeBlock Physical.Orbit

def SamePrimes (a b : PrimeWords) : Prop :=
  a.p=b.p ∧ ((a.q=b.q ∧ a.r=b.r) ∨ (a.q=b.r ∧ a.r=b.q))

def rowStar (I : Indices) (i : Fin 3) : Bool := decide (∃ j : Fin 4, I j i=1)

def starCount (I : Indices) : ℕ := (rowStar I 1).toNat + (rowStar I 2).toNat

private def signatureStar (a : Orbit.D) : Bool := decide (∃ j : Fin 4, Audit.digit a j=1)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem signature_unchanged :
    (∀ a, signatureStar (Orbit.neg a)=signatureStar a) ∧
    (∀ b a, signatureStar (sw b a)=signatureStar a) := by decide +kernel

private theorem rel_stars {s k : Sig} (H : Rel s k) (t : ℕ) :
    starCount (sigIndices t s)=starCount (sigIndices t k) := by
  have E (u : Sig) : starCount (sigIndices t u) =
      (signatureStar u.x).toNat+(signatureStar u.y).toNat := rfl
  simp only [E]
  induction H with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | flipX s => simp [nx,signature_unchanged.1]
  | flipY s => simp [ny,signature_unchanged.1]
  | exchange s => exact Nat.add_comm _ _
  | columns b s => simp [cols,signature_unchanged.2]

private theorem sig_range {t : ℕ} (ht : t≤6) (s : Sig) : InRange (sigIndices t s) := by
  intro j i
  fin_cases i
  · change (if j=s.m then t else 0) ≤ 6
    split <;> omega
  · change Audit.digit s.x j≤2
    unfold Audit.digit
    omega
  · change Audit.digit s.y j≤2
    unfold Audit.digit
    omega

private theorem sig_cols (t : ℕ) (c : Bool) (s : Sig) :
    sigIndices t (cols c s) = swapColumns (sigIndices t s) c := by
  funext j i
  have E : j=perm c s.m ↔ perm c j=s.m := by
    constructor
    · intro H; rw [H,unary.2.2.2.2]
    · intro H; rw [←H,unary.2.2.2.2]
  change sigIndices t (cols c s) j i = sigIndices t s (perm c j) i
  simp only [sigIndices,cols,unary.2.2.2.1,E]

private theorem sig_flip (t : ℕ) (s : Sig) :
    sigIndices t (nx s) = flipLowerIndices (sigIndices t s) false ∧
    sigIndices t (ny s) = flipLowerIndices (sigIndices t s) true := by
  constructor <;> funext j i <;> fin_cases i
  · rfl
  · exact unary.2.2.1 _ _
  · rfl
  · rfl
  · rfl
  · exact unary.2.2.1 _ _

private theorem sig_exch (t : ℕ) (s : Sig) :
    sigIndices t (exch s) = exchangeLowerIndices (sigIndices t s) := by
  funext j i
  fin_cases i <;> rfl

private def Realized (base : PrimeWords) (t : ℕ) (x y : ℤ) (s : Sig) : Prop :=
  ∃ D : PrimeWords, SamePrimes base D ∧ Fits (words D (sigIndices t s)) x y

private theorem rel_realized (base : PrimeWords) {t : ℕ} (ht : t≤6) {x y : ℤ} {s k : Sig} (H : Rel s k) :
    Realized base t x y s ↔ Realized base t x y k := by
  have n : ∀ z : Orbit.D, Orbit.neg (Orbit.neg z)=z := by decide
  have sws : ∀ (c : Bool) (s : Sig), cols c (cols c s)=s := by
    have B : ∀ (c : Bool) (z : Orbit.D), sw c (sw c z)=z := by decide +kernel
    intro c s
    cases s
    simp [cols,B,unary.2.2.2.2]
  have C {s : Sig} (b : Bool) : Realized base t x y s → Realized base t x y (cols b s) := by
    rintro ⟨D,pos,H⟩
    exact ⟨D,pos,by rw [sig_cols]; exact swapColumns_fits H b⟩
  have L {s : Sig} : Realized base t x y s → Realized base t x y (nx s) := by
    rintro ⟨D,pos,H⟩
    exact ⟨flipLower D false,by simpa [flipLower,SamePrimes] using pos,by rw [(sig_flip t s).1]; exact flipLower_fits (sig_range ht s) H false⟩
  have R {s : Sig} : Realized base t x y s → Realized base t x y (ny s) := by
    rintro ⟨D,pos,H⟩
    exact ⟨flipLower D true,by simpa [flipLower,SamePrimes] using pos,by rw [(sig_flip t s).2]; exact flipLower_fits (sig_range ht s) H true⟩
  have X {s : Sig} : Realized base t x y s → Realized base t x y (exch s) := by
    rintro ⟨D,pos,H⟩
    exact ⟨exchangeLower D,⟨pos.1,pos.2.elim Or.inr Or.inl⟩,by rw [sig_exch]; exact exchangeLower_fits H⟩
  induction H with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | flipX s => exact ⟨L,fun h => by simpa only [nx,n] using L (s:=nx s) h⟩
  | flipY s => exact ⟨R,fun h => by simpa only [ny,n] using R (s:=ny s) h⟩
  | exchange s => exact ⟨X,fun h => X (s:=exch s) h⟩
  | columns b s => exact ⟨C b,fun h => by simpa only [sws] using C (s:=cols b s) b h⟩

private theorem relCanon (s : Sig) : Rel s (canonical s) := by
  have move : Rel s (moved s) := by
    rcases s with ⟨m,x,y⟩
    fin_cases m
    · exact .refl _
    · exact .columns true _
    · exact .refl _
    · exact .columns false _
  have one : Rel s (first s) := move.trans (relSorted _)
  unfold canonical
  split
  · exact one
  · exact (one.trans (.columns _ _)).trans (relSorted _)

private theorem move_rel (s : Sig) : Rel s (moved s) := by
  rcases s with ⟨m,x,y⟩
  fin_cases m
  · exact .refl _
  · exact .columns true _
  · exact .refl _
  · exact .columns false _

private theorem rel_admissible {s t : Sig} (H : Rel s t) : Admissible s ↔ Admissible t := by
  have digit_le (x : Orbit.D) (j : Fin 4) : Audit.digit x j≤2 := by
    unfold Audit.digit; omega
  have flip_one (x : Orbit.D) (j : Fin 4) : 2-Audit.digit x j=1 ↔ Audit.digit x j=1 := by
    have := digit_le x j
    omega
  have flip_eq (x : Orbit.D) (i j : Fin 4) :
      2-Audit.digit x i = 2-Audit.digit x j ↔ Audit.digit x i = Audit.digit x j := by
    have := digit_le x i
    have := digit_le x j
    omega
  have nX (s : Sig) : Admissible s ↔ Admissible (nx s) := by
    simp only [Admissible,nx,unary.2.2.1,flip_one,ne_eq,flip_eq]
  have nY (s : Sig) : Admissible s ↔ Admissible (ny s) := by
    simp only [Admissible,ny,unary.2.2.1,flip_one,ne_eq,flip_eq]
  have sws (c : Bool) (s : Sig) : cols c (cols c s)=s := by
    have B : ∀ (c : Bool) (z : Orbit.D), sw c (sw c z)=z := by decide +kernel
    cases s
    simp [cols,B,unary.2.2.2.2]
  have col (c : Bool) (s : Sig) (h : Admissible s) : Admissible (cols c s) := by
    simp only [Admissible,cols,unary.2.2.2.1] at ⊢
    have rev (j : Fin 4) := unary.2.2.2.2 c j
    have inj : Function.Injective (perm c) := (show Function.LeftInverse (perm c) (perm c) from rev).injective
    refine ⟨?_,?_,?_,?_⟩
    · exact fun i j a b => inj (h.1 _ _ a b)
    · exact fun i j a b => inj (h.2.1 _ _ a b)
    · obtain ⟨j,hj⟩ := h.2.2.1
      exact ⟨perm c j,by rwa [rev]⟩
    · intro i j ij im jm
      apply h.2.2.2 _ _ (fun z => ij (inj z))
      · intro z
        exact im (by rw [←z,rev])
      · intro z
        exact jm (by rw [←z,rev])
  have ex (s : Sig) (h : Admissible s) : Admissible (exch s) := by
    refine ⟨h.2.1,h.1,?_,?_⟩
    · obtain ⟨j,hj⟩ := h.2.2.1
      exact ⟨j,hj.symm⟩
    · exact fun i j ij im jm => (h.2.2.2 i j ij im jm).symm
  induction H with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | flipX s => exact nX s
  | flipY s => exact nY s
  | exchange s => exact ⟨ex s,ex (exch s)⟩
  | columns b s => exact ⟨col b s,fun h => sws b s ▸ col b (cols b s) h⟩

private theorem first_marker (s : Sig) : (first s).m=0 ∨ (first s).m=2 := by
  rcases s with ⟨m,x,y⟩
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

private theorem first_lower (s : Sig) :
    (first s).x ≤ (first s).y ∧ (first s).y.val ≤ 40 := by
  unfold first sorted
  exact ⟨(min_le_left ..).trans (le_max_left ..),
    max_le (unary.2.1 _).2 (unary.2.1 _).2⟩

private def smallRow (x : Fin 41) : Orbit.D := ⟨x.val,x.isLt.trans (by decide)⟩

private theorem first_mem {s : Sig} (H : Admissible s) : first s ∈ normalizedSignatures (first s).m := by
  have rel : Rel s (first s) := (move_rel s).trans (relSorted _)
  have D := (rel_admissible rel).mp H
  obtain ⟨ord,bd⟩ := first_lower s
  have ordN : (first s).x.val ≤ (first s).y.val := ord
  let x : Fin 41 := ⟨(first s).x.val,by omega⟩
  let y : Fin 41 := ⟨(first s).y.val,by omega⟩
  unfold normalizedSignatures
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_finRange _,?_⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩,decide_eq_true ⟨ord,D⟩⟩

/-- Every board in the one- or two-star scope realizes a label of the
executable geometric catalogue. -/
theorem geometric_of_fit_preserving {D : PrimeWords} {I : Indices} (range : InRange I)
    {m₀ x y : ℤ} (distinct : (grid m₀ x y).Injective2) (fit : Fits (words D I) x y)
    (unique : ∀ i, AtMostOne (fun j => 0<I j i ∧ I j i<2*exponents i))
    (middle : ∃ j, I j 0=1 ∨ I j 0=2 ∨ I j 0=4 ∨ I j 0=5)
    (star : ∃ j : Fin 4, I j 1=1 ∨ I j 2=1) :
    ∃ (code : Geometry.ProfileCode) (D' : PrimeWords), code ∈ geometricCodes ∧ Fits (words D' code.indices) x y ∧
      SamePrimes D D' ∧ starCount code.indices=starCount I := by
  obtain ⟨m,hm⟩ := middle
  obtain ⟨J,JR,JF,Jm,Jext,Jbal⟩ := normalize_first range fit (unique 0) m hm
  let a (j : Fin 4) : Fin 3 := ⟨J j 1,Nat.lt_succ_of_le (JR j 1)⟩
  let b (j : Fin 4) : Fin 3 := ⟨J j 2,Nat.lt_succ_of_le (JR j 2)⟩
  let s : Sig := ⟨m,Physical.code a,Physical.code b⟩
  have e₁ (j : Fin 4) : Audit.digit s.x j = J j 1 := Physical.code_digit a j
  have e₂ (j : Fin 4) : Audit.digit s.y j = J j 2 := Physical.code_digit b j
  have bal₁ (j : Fin 4) : J j 1=1 ↔ I j 1=1 := Jbal j 1
  have bal₂ (j : Fin 4) : J j 2=1 ↔ I j 2=1 := Jbal j 2
  have uniq₁ (j k : Fin 4) (h : J j 1=1) (g : J k 1=1) : j=k :=
    unique 1 j k (by change 0<I j 1 ∧ I j 1<2; rw [(bal₁ j).mp h]; decide)
      (by change 0<I k 1 ∧ I k 1<2; rw [(bal₁ k).mp g]; decide)
  have uniq₂ (j k : Fin 4) (h : J j 2=1) (g : J k 2=1) : j=k :=
    unique 2 j k (by change 0<I j 2 ∧ I j 2<2; rw [(bal₂ j).mp h]; decide)
      (by change 0<I k 2 ∧ I k 2<2; rw [(bal₂ k).mp g]; decide)
  have inj := indices_injective distinct JF
  have adm : Admissible s := by
    refine ⟨?_,?_,?_,?_⟩
    · intro j k h g
      exact uniq₁ j k ((e₁ j).symm.trans h) ((e₁ k).symm.trans g)
    · intro j k h g
      exact uniq₂ j k ((e₂ j).symm.trans h) ((e₂ k).symm.trans g)
    · obtain ⟨j,h⟩ := star
      exact ⟨j,h.elim (fun h => Or.inl ((e₁ j).trans ((bal₁ j).mpr h)))
        (fun h => Or.inr ((e₂ j).trans ((bal₂ j).mpr h)))⟩
    · intro j k neq jn kn
      rw [e₁,e₁,e₂,e₂]
      by_contra! h
      apply neq (inj ?_)
      funext i
      fin_cases i
      · exact (Jext j jn).trans (Jext k kn).symm
      · exact h.1
      · exact h.2
  let t := J m 0
  have ht : t≤6 := JR m 0
  have tm : t ∈ [1,2] := by
    rcases Jm with h|h <;> simp [t,h]
  have E : sigIndices t s=J := by
    funext j i
    fin_cases i
    · change (if j=m then J m 0 else 0)=J j 0
      by_cases h : j=m
      · simp [h]
      · simp [h,Jext j h]
    · exact e₁ j
    · exact e₂ j
  let u := first s
  have rel : Rel s (canonical u) := ((move_rel s).trans (relSorted _)).trans (relCanon u)
  obtain ⟨D',same,HF⟩ := (rel_realized D ht (x:=x) (y:=y) rel).mp
    ⟨D,⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,E.symm ▸ JF⟩
  let label := encodeProfile (sigIndices t (canonical u))
  have mem : label ∈ geometricLayer t u.m :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨u,first_mem adm,rfl⟩)
  have F : label.indices=sigIndices t (canonical u) := encodeProfile_roundtrip (sig_range ht _)
  refine ⟨label,D',?_,F.symm ▸ HF,same,?_⟩
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at tm
    rcases tm with h|h <;> rcases first_marker s with e|e
    · exact List.mem_append_left _ (by simpa only [h,show u.m=0 from e] using mem)
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (by simpa only [h,show u.m=2 from e] using mem)))
    · exact List.mem_append_right _ (List.mem_append_left _
        (by simpa only [h,show u.m=0 from e] using mem))
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (by simpa only [h,show u.m=2 from e] using mem)))
  · rw [F,←rel_stars rel t,E]
    unfold starCount rowStar
    simp only [bal₁,bal₂]

#print axioms geometric_of_fit_preserving
end ThreePrimeResidual.CubedContent.SingleStar
