import MagicSquareResearch.ThreePrimeBinaryOrbit

/-! Transporting the three Gaussian blocks together with their prime-power norms. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

def namedWord (n : Fin 28) (A : Fin 3 → G) (j : Fin 4) := value A (namedDigit n j)

def inverseRow (p : Fin 6) := rowPerm (![0,1,2,4,3,5] p)
private theorem permInverse : ∀ (p : Fin 6) (i : Fin 3),
    inverseRow p (rowPerm p i)=i ∧ rowPerm p (inverseRow p i)=i := by decide

def reorder (A : Fin 3 → G) (h : Fin 24) : Fin 3 → G := fun i =>
  let t := inverseRow ⟨h.val/4,by omega⟩ i
  side (axis ⟨h.val%4,by omega⟩ t) (A t)

theorem reordered_blocks {A : Fin 3 → G} (B : Blocks A) (h : Fin 24) : Blocks (reorder A h) := by
  let p : Fin 6 := ⟨h.val/4,by omega⟩
  have inv : Function.Injective (inverseRow p) := fun i j eq =>
    ((permInverse p i).2.symm.trans (congrArg (rowPerm p) eq)).trans (permInverse p j).2
  exact ⟨fun i => side_primitive (B.primitive _) _,fun i => by simpa [reorder,side_norm] using B.odd (inverseRow p i),
    fun i => by simpa [reorder,side_norm] using B.big (inverseRow p i),
    fun i j ne => by simpa [reorder,side_norm] using B.cop _ _ (fun h => ne (inv h))⟩

private theorem reordered_word (n : Fin 28) (A : Fin 3 → G) (j : Fin 4) (h : Fin 24) :
    value A (named n h j)=namedWord n (reorder A h) j := by
  let p : Fin 6 := ⟨h.val/4,by omega⟩
  let s : Fin 4 := ⟨h.val%4,by omega⟩
  let f (i : Fin 3) := part (reorder A h i) (namedDigit n j i)
  have sw (a : G) (b : Bool) (d : Digit) :
      part a (if b then d else complement d)=part (side b a) d := by
    cases b <;> fin_cases d <;> simp [part,complement,side,star_star,mul_comm]
  have atRow (i : Fin 3) : part (A i) (named n h j i)=f (rowPerm p i) := by
    change part (A i) (if axis s i then namedDigit n j (rowPerm p i) else complement (namedDigit n j (rowPerm p i)))=
      part (side (axis s (inverseRow p (rowPerm p i))) (A (inverseRow p (rowPerm p i)))) _
    rw [sw,(permInverse _ _).1]
  have prod (q : Fin 6) : f (rowPerm q 0)*f (rowPerm q 1)*f (rowPerm q 2)=f 0*f 1*f 2 := by
    fin_cases q
    · rfl
    · change f 0*f 2*f 1 = _; ac_rfl
    · change f 1*f 0*f 2 = _; ac_rfl
    · change f 1*f 2*f 0 = _; ac_rfl
    · change f 2*f 0*f 1 = _; ac_rfl
    · change f 2*f 1*f 0 = _; ac_rfl
  exact (by change part (A 0) _ * part (A 1) _ * part (A 2) _=f 0*f 1*f 2; rw [atRow,atRow,atRow]; exact prod p)

private theorem unpack_abs (A : Fin 3 → G) (v : Vector) :
    |offset (value A (unpack (index v)))|=|offset (value A v)| := by
  rcases projection v with h|h <;> rw [h]
  rw [flip_value]
  simp [offset,←star_pow,Zsqrtd.im_star]

private theorem pair_key : ∀ (a b c d : K), pairKey a b=pairKey c d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by decide +kernel

/-- The selected representative uses the original three norm blocks, with
the row permutation recorded rather than any ordering by magnitude. -/
theorem named_switch {M : Rows} {a b c : G} {x y : ℤ} (bin : BalancedExtreme M)
    (S : Matches M a b c x y) (orbit : NamedOrbit (fun j => index (binaryMatrix M j))) :
    ∃ (n : Fin 28) (h : Fin 24),
      signature (fun j => index (binaryMatrix M j))=signature (fun j => index (named n h j)) ∧
      Fits (namedWord n (reorder ![a^2,b,c] h)) x y := by
  obtain ⟨n,h,H⟩ := orbit
  let T : Fin 3 → G := ![a^2,b,c]
  let A := reorder T h
  refine ⟨n,h,H,?_⟩
  have transfer {i j : Fin 4} (eq : index (binaryMatrix M i)=index (named n h j)) :
      |offset (namedWord n A j)|=|directions x y i| := by
    rw [←reordered_word,←unpack_abs T (named n h j),←eq]
    rw [unpack_abs,real_word bin]
    exact (S i).symm
  have left := pair_key _ _ _ _ (congrArg Prod.fst H)
  have right := pair_key _ _ _ _ (congrArg Prod.snd H)
  constructor
  · rcases left with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl ⟨transfer ha,transfer hb⟩
    · exact Or.inr ⟨transfer hb,transfer ha⟩
  · rcases right with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl ⟨transfer ha,transfer hb⟩
    · exact Or.inr ⟨transfer hb,transfer ha⟩

theorem named_realization {M : Rows} {a b c : G} {x y : ℤ} (bin : BalancedExtreme M)
    (S : Matches M a b c x y) (B : Blocks ![a^2,b,c]) (orbit : NamedOrbit (fun j => index (binaryMatrix M j))) :
    ∃ (n : Fin 28) (h : Fin 24) (A : Fin 3 → G), Blocks A ∧
      (∀ i, normZ (A i)=normZ ((![a^2,b,c] : Fin 3 → G) (inverseRow ⟨h.val/4,by omega⟩ i))) ∧
      Fits (namedWord n A) x y := by
  obtain ⟨n,h,_,F⟩ := named_switch bin S orbit
  exact ⟨n,h,_,reordered_blocks B h,fun i => side_norm ..,F⟩

#print axioms named_switch
#print axioms named_realization
end ThreePrimeResidual.Physical.Binary
