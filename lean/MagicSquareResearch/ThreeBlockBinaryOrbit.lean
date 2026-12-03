import MagicSquareResearch.ThreeBlockBinarySupport
import MagicSquareResearch.ThreePrimeBinaryGrid
import MagicSquareResearch.ThreePrimeBinaryNamed

/-! The physical switching certificate with arbitrary Gaussian row blocks. -/
namespace ThreePrimeResidual.Physical.Binary.ThreeBlock
open MagicSquareCenter

private theorem projected_magnitude (A : Fin 3 → G) (v : Vector) :
    |offset (value A (unpack (index v)))| = |offset (value A v)| := by
  rcases projection v with h|h <;> rw [h]
  rw [flip_value]
  simp [offset,←star_pow,Zsqrtd.im_star]

private theorem keeps_balanced (v : Vector) (i : Fin 3) : unpack (index v) i=1 ↔ v i=1 := by
  rcases projection v with h|h <;> rw [h]
  exact (by decide : ∀ t : Digit, complement t=1 ↔ t=1) _

/-- Translate geometric incidence and frustration to the tests consumed by the census. -/
private theorem passes (w : Fin 4 → K) (nonzero : ∀ j, w j ≠ 0) (inj : Function.Injective w)
    (single : ∀ i, AtMostOne (fun j => unpack (w j) i = 1))
    (starred : ∃ j i, unpack (w j) i = 1)
    (frust : ∀ o, ¬Coherent (fun j => unpack (w j)) o) :
    accepted (w 0) (w 1) (w 2) (w 3) = true := by
  have mask : ∀ a b : K, (balancedMask a &&& balancedMask b)=0 ↔
      ∀ i : Fin 3, unpack a i=1 → unpack b i≠1 := by decide +kernel
  have sep (a b : Fin 4) (ne : a≠b) := (mask _ _).mpr (fun i l r => ne (single i a b l r))
  have pos : ∀ a : K, 0<balancedMask a ↔ ∃ i : Fin 3, unpack a i=1 := by decide +kernel
  obtain ⟨j,J⟩ := starred
  have gt := (pos _).2 J
  have nz : balancedMask (w 0)+balancedMask (w 1)+balancedMask (w 2)+balancedMask (w 3)≠0 := by
    fin_cases j
    · change 0<balancedMask (w 0) at gt; omega
    · change 0<balancedMask (w 1) at gt; omega
    · change 0<balancedMask (w 2) at gt; omega
    · change 0<balancedMask (w 3) at gt; omega
  have tri : ∀ a b c : K, (orientationMask a &&& orientationMask b &&& orientationMask c)=0 ↔
      ¬∃ s : Fin 4, compatible s (unpack a) ∧ compatible s (unpack b) ∧ compatible s (unpack c) := by
    decide +kernel
  have t (o : Fin 4) := (tri (w (retained o 0)) (w (retained o 1)) (w (retained o 2))).2 (by
    rintro ⟨s,a,b,c⟩
    exact frust o ⟨s,by intro i; fin_cases i <;> assumption⟩)
  have diff (a b : Fin 4) (ne : a≠b) : w a ≠ w b := fun eq => ne (inj eq)
  unfold accepted
  split
  · rename_i bad
    simp [nonzero,diff] at bad
  · dsimp only
    split
    · rename_i bad
      simp [sep] at bad
      omega
    · exact decide_eq_true ⟨t 3,t 2,t 1,t 0⟩

/-- The physical orbit test needs only the block axioms, incidence of the
balanced entries and at least one such entry. -/
theorem physical_orbit_of_balanced {A : Fin 3 → G} (B : Blocks A) {M : Matrix3} {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (S : Aligned A M x y)
    (single : ∀ i, AtMostOne (fun j => M j i=1)) (starred : ∃ j i, M j i=1) :
    NamedOrbit (fun j => index (M j)) := by
  let w := fun j => index (M j)
  let V := fun j => unpack (w j)
  have eq (j) : |offset (value A (V j))| = |directions x y j| :=
    (projected_magnitude A (M j)).trans (S j)
  have fit : Fits (fun j => value A (V j)) x y := ⟨Or.inl ⟨eq 0,eq 1⟩,Or.inl ⟨eq 2,eq 3⟩⟩
  obtain ⟨nz,inj⟩ := MagicNumbers.magnitudes_of_fits distinct fit
  apply orbit_complete w
  apply passes
  · intro j hz
    apply nz j
    change offset (value A (unpack (w j))) = 0
    rw [hz]
    change offset (((A 0)*star (A 0))*((A 1)*star (A 1))*((A 2)*star (A 2)))=0
    simp only [←Zsqrtd.norm_eq_mul_conj,offset,←Int.cast_mul,←Int.cast_pow,Zsqrtd.im_intCast]
  · intro i j h
    apply inj
    change |offset (value A (unpack (w i)))| = |offset (value A (unpack (w j)))|
    rw [h]
  · exact fun i l j a b => single i l j
      ((keeps_balanced _ _).mp a) ((keeps_balanced _ _).mp b)
  · obtain ⟨j,i,b⟩ := starred
    exact ⟨j,i,(keeps_balanced _ _).mpr b⟩
  · intro o
    by_cases edge : 2≤o.val
    · exact no_coherent_edge B edge eq nz
    · exact no_coherent_corner B (by omega) eq nz inj

theorem physical_orbit {e p k} (H : Powers e p k) {A : Fin 3 → G} (B : Blocks A)
    (N : ∀ i, normZ (A i) = (p i : ℤ) ^ k i) {M : Matrix3} {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) (S : Aligned A M x y) :
    NamedOrbit (fun j => index (M j)) :=
  physical_orbit_of_balanced B distinct S (single_star H N prim sq S)
    (has_balanced H B N prim distinct sq S)

private theorem switched_value (A : Fin 3 → G) (n : Fin 28) (h : Fin 24) (j : Fin 4) :
    value A (named n h j) = namedWord n (reorder A h) j := by
  let r : Fin 6 := ⟨h.val/4,by omega⟩
  have inv : ∀ (t : Fin 6) (i : Fin 3), inverseRow t (rowPerm t i)=i ∧ rowPerm t (inverseRow t i)=i :=
    by decide
  let perm : Fin 3 ≃ Fin 3 := ⟨rowPerm r,inverseRow r,fun i => (inv r i).1,fun i => (inv r i).2⟩
  let f (i : Fin 3) := part (reorder A h i) (namedDigit n j i)
  have sw (a : G) (b : Bool) (d : Digit) :
      part a (if b then d else complement d)=part (side b a) d := by
    cases b <;> fin_cases d <;> simp [part,complement,side,star_star,mul_comm]
  have atRow (i : Fin 3) : part (A i) (named n h j i) = f (perm i) := by
    change part (A i) (if axis _ i then namedDigit n j (rowPerm r i) else complement (namedDigit n j (rowPerm r i)))=
      part (side (axis _ (inverseRow r (rowPerm r i))) (A (inverseRow r (rowPerm r i)))) _
    rw [sw,(inv r i).1]
    rfl
  change part (A 0) _ * part (A 1) _ * part (A 2) _ = f 0 * f 1 * f 2
  rw [atRow,atRow,atRow]
  simpa only [Fin.prod_univ_three] using perm.prod_comp f

/-- Switch generators and carry both physical pairs through the same orbit witness. -/
theorem named_fit {A : Fin 3 → G} {M : Matrix3} {x y : ℤ} (S : Aligned A M x y)
    (orbit : NamedOrbit (fun j => index (M j))) :
    ∃ (n : Fin 28) (h : Fin 24),
      signature (fun j => index (M j))=signature (fun j => index (named n h j)) ∧
      Fits (namedWord n (reorder A h)) x y := by
  obtain ⟨n,h,key⟩ := orbit
  refine ⟨n,h,key,?_⟩
  have pair : ∀ (a b c d : K), pairKey a b=pairKey c d → (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by decide +kernel
  have trans {i j : Fin 4} (eq : index (M i)=index (named n h j)) :
      |offset (namedWord n (reorder A h) j)| = |directions x y i| := by
    rw [←switched_value,←projected_magnitude A (named n h j),←eq,projected_magnitude,S i]
  constructor
  · rcases pair _ _ _ _ (congrArg Prod.fst key) with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨trans a,trans b⟩
    · exact Or.inr ⟨trans b,trans a⟩
  · rcases pair _ _ _ _ (congrArg Prod.snd key) with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨trans a,trans b⟩
    · exact Or.inr ⟨trans b,trans a⟩

#print axioms physical_orbit_of_balanced
#print axioms physical_orbit
#print axioms named_fit
end ThreePrimeResidual.Physical.Binary.ThreeBlock
