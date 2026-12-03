import MagicSquareResearch.ThreePrimeCubedContentNormalize
import MagicSquareResearch.ThreePrimeCubedContentPhysical

/-! The finite physical scope of the cubed-profile catalogue. -/
namespace ThreePrimeResidual.CubedContent.Geometry
open StageTwo Physical MagicSquareCenter
open Physical.Binary.ThreeBlock Physical.Orbit

abbrev ProfileCode := ℕ × ℕ × ℕ

def ProfileCode.indices (code : ProfileCode) :=
  profile code.1 code.2.1 code.2.2

private def decimalRow (I : Indices) (i : Fin 3) : ℕ :=
  1000*I 0 i + 100*I 1 i + 10*I 2 i + I 3 i

def encodeProfile (I : Indices) : ProfileCode :=
  (decimalRow I 0,decimalRow I 1,decimalRow I 2)

private theorem decimal_row_digit (I : Indices) (i : Fin 3) (bd : ∀ j, I j i < 10)
    (j : Fin 4) : decimalRow I i / 10^(3-j.val) % 10 = I j i := by
  have b0 := bd 0
  have b1 := bd 1
  have b2 := bd 2
  have b3 := bd 3
  fin_cases j
  · change decimalRow I i / 1000 % 10 = I 0 i
    unfold decimalRow
    omega
  · change decimalRow I i / 100 % 10 = I 1 i
    unfold decimalRow
    omega
  · change decimalRow I i / 10 % 10 = I 2 i
    unfold decimalRow
    omega
  · change decimalRow I i / 1 % 10 = I 3 i
    rw [Nat.div_one]
    unfold decimalRow
    omega

theorem encodeProfile_roundtrip {I : Indices} (range : InRange I) :
    (encodeProfile I).indices = I := by
  have bound (j i) : I j i < 10 := (range j i).trans_lt ((show ∀ i : Fin 3, 2*exponents i<10 by decide) i)
  funext j i
  fin_cases i
  · exact decimal_row_digit I 0 (fun j => bound j 0) j
  · exact decimal_row_digit I 1 (fun j => bound j 1) j
  · exact decimal_row_digit I 2 (fun j => bound j 2) j

def sigIndices (t : ℕ) (s : Sig) : Indices := fun j i =>
  ![if j=s.m then t else 0,Audit.digit s.x j,Audit.digit s.y j] i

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

private def Realized (t : ℕ) (x y : ℤ) (s : Sig) : Prop :=
  ∃ D : PrimeWords, Fits (words D (sigIndices t s)) x y

private theorem rel_realized {t : ℕ} (ht : t≤6) {x y : ℤ} {s k : Sig} (H : Rel s k) :
    Realized t x y s ↔ Realized t x y k := by
  have n : ∀ z : Orbit.D, Orbit.neg (Orbit.neg z)=z := by decide
  have sws : ∀ (c : Bool) (s : Sig), cols c (cols c s)=s := by
    have B : ∀ (c : Bool) (z : Orbit.D), sw c (sw c z)=z := by decide +kernel
    intro c s
    cases s
    simp [cols,B,unary.2.2.2.2]
  have C {s : Sig} (b : Bool) : Realized t x y s → Realized t x y (cols b s) := by
    rintro ⟨D,H⟩
    exact ⟨D,by rw [sig_cols]; exact swapColumns_fits H b⟩
  have L {s : Sig} : Realized t x y s → Realized t x y (nx s) := by
    rintro ⟨D,H⟩
    exact ⟨flipLower D false,by rw [(sig_flip t s).1]; exact flipLower_fits (sig_range ht s) H false⟩
  have R {s : Sig} : Realized t x y s → Realized t x y (ny s) := by
    rintro ⟨D,H⟩
    exact ⟨flipLower D true,by rw [(sig_flip t s).2]; exact flipLower_fits (sig_range ht s) H true⟩
  have X {s : Sig} : Realized t x y s → Realized t x y (exch s) := by
    rintro ⟨D,H⟩
    exact ⟨exchangeLower D,by rw [sig_exch]; exact exchangeLower_fits H⟩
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

def Admissible (s : Sig) : Prop :=
  AtMostOne (fun j => Audit.digit s.x j=1) ∧
  AtMostOne (fun j => Audit.digit s.y j=1) ∧
  (∃ j : Fin 4, Audit.digit s.x j=1 ∨ Audit.digit s.y j=1) ∧
  ∀ i j : Fin 4, i≠j → i≠s.m → j≠s.m →
    Audit.digit s.x i≠Audit.digit s.x j ∨ Audit.digit s.y i≠Audit.digit s.y j

instance (s : Sig) : Decidable (Admissible s) := by
  unfold Admissible AtMostOne
  infer_instance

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

/-- Only the two marker positions and the ordered, oriented lower rows are
needed to generate the physical signatures. -/
def normalizedSignatures (m : Fin 4) : List Sig :=
  (List.finRange 41).flatMap fun x =>
    ((List.finRange 41).map fun y => (⟨m,smallRow x,smallRow y⟩ : Sig)).filter fun s =>
      decide (s.x ≤ s.y ∧ Admissible s)

def geometricLayer (t : ℕ) (m : Fin 4) : List ProfileCode :=
  (((normalizedSignatures m).map fun s => encodeProfile (sigIndices t (canonical s)))).eraseDups

def geometricCodes : List ProfileCode :=
  geometricLayer 1 0 ++ (geometricLayer 2 0 ++ (geometricLayer 1 2 ++ geometricLayer 2 2))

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
theorem geometric_of_fit {D : PrimeWords} {I : Indices} (range : InRange I)
    {m₀ x y : ℤ} (distinct : (grid m₀ x y).Injective2) (fit : Fits (words D I) x y)
    (unique : ∀ i, AtMostOne (fun j => 0<I j i ∧ I j i<2*exponents i))
    (middle : ∃ j, I j 0=1 ∨ I j 0=2 ∨ I j 0=4 ∨ I j 0=5)
    (star : ∃ j : Fin 4, I j 1=1 ∨ I j 2=1) :
    ∃ (code : ProfileCode) (D' : PrimeWords), code ∈ geometricCodes ∧ Fits (words D' code.indices) x y := by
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
  obtain ⟨D',HF⟩ := (rel_realized ht (x:=x) (y:=y) rel).mp ⟨D,E.symm ▸ JF⟩
  let label := encodeProfile (sigIndices t (canonical u))
  have mem : label ∈ geometricLayer t u.m :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨u,first_mem adm,rfl⟩)
  refine ⟨label,D',?_,?_⟩
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at tm
    rcases tm with h|h <;> rcases first_marker s with e|e
    · exact List.mem_append_left _ (by simpa only [h,show u.m=0 from e] using mem)
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (by simpa only [h,show u.m=2 from e] using mem)))
    · exact List.mem_append_right _ (List.mem_append_left _
        (by simpa only [h,show u.m=0 from e] using mem))
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (by simpa only [h,show u.m=2 from e] using mem)))
  · dsimp only [label]
    rwa [encodeProfile_roundtrip (sig_range ht _)]

#print axioms geometric_of_fit
end ThreePrimeResidual.CubedContent.Geometry
