import MagicSquareResearch.ThreePrimeDoubleInteriorProgression
import MagicSquareResearch.ThreePrimeCubedContent
import MagicSquareResearch.WitnessFourPrimeSharedColumn
import MagicSquareResearch.FiveFactorPrimitivity

/-! The shared-corner restrictions on the physical opposite pairs. -/
namespace ThreePrimeResidual.DoubleInterior

open MagicSquareCenter Physical
open Physical.Binary.ThreeBlock
open MagicSquareCenter.Witness.FourPrimeSharedColumn (shared_offset_dvd)

abbrev depths : Fin 3 → ℕ := ![2,2,1]

private def side (z : G) (s : Bool) : G := if s then z else star z

private theorem abs_star (z : G) : |offset (star z)| = |offset z| := by
  simp [offset, ← star_pow, Zsqrtd.im_star]

private theorem conjugate_magnitude (a b r : G) :
    |offset (a^4*b^4*r^2)| = |offset ((star a)^4*(star b)^4*(star r)^2)| := by
  rw [← abs_star (a^4*b^4*r^2)]
  congr 2
  simp only [star_mul, star_pow]
  ring

private theorem oriented {P Q R : G} {i j k : ℕ}
    (hi : i=0 ∨ i=4) (hj : j=0 ∨ j=4) (hk : k=0 ∨ k=2) :
    ∃ t u : Bool,
      |offset (side P t ^ 4 * side Q u ^ 4 * R^2)| =
      |offset (block P 4 i * block Q 4 j * block R 2 k)| := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact ⟨true, true, by simpa [block, side] using conjugate_magnitude P Q R⟩
  · exact ⟨false, false, by norm_num [block, side]⟩
  · exact ⟨true, false, by simpa [block, side] using conjugate_magnitude P (star Q) R⟩
  · exact ⟨false, true, by norm_num [block, side]⟩
  · exact ⟨false, true, by simpa [block, side] using conjugate_magnitude (star P) Q R⟩
  · exact ⟨true, false, by norm_num [block, side]⟩
  · exact ⟨false, false, by simpa [block, side] using conjugate_magnitude (star P) (star Q) R⟩
  · exact ⟨true, true, by norm_num [block, side]⟩

private theorem pm_comp {A : Type*} [AddGroup A] {x y z : A}
    (h : PM x y) (k : PM y z) : PM x z := by
  rcases h with h | h <;> rcases k with k | k <;> simp [PM,h,k]

private theorem pm_flip {A : Type*} [AddGroup A] {x y : A} (h : PM x y) : PM y x := by
  rcases h with h | h <;> simp [PM,h]

private theorem pm_cast {A : Type*} [Ring A] {x y : ℤ} (h : |x|=|y|) :
    PM (x:A) (y:A) := by
  rcases abs_eq_abs.mp h with h | h <;> simp [PM,h]

private theorem corner_pm {A : Type*} [CommRing A] {s : Fin 4} (corner : s.val<2)
    {x y : ℤ} (zero : (directions x y s : A)=0) (i j : Fin 3) :
    PM (directions x y (retained s i) : A) (directions x y (retained s j) : A) := by
  let k : A := if s=0 then (y:A) else (x:A)
  have D (i : Fin 3) : PM (directions x y (retained s i) : A) k := by
    fin_cases s
    · have X : (x:A)=0 := by simpa [directions] using zero
      fin_cases i <;> simp [directions, retained, k, PM, X]
    · have Y : (y:A)=0 := by simpa [directions] using zero
      fin_cases i <;> simp [directions, retained, k, PM, Y]
    · norm_num at corner
    · norm_num at corner
  exact pm_comp (D i) (pm_flip (D j))

private theorem repeated_side :
    ∀ (u v : Fin 3 → Bool), Function.Injective (fun i => (u i,v i)) →
      ∃ i j, u i=u j ∧ v i=true ∧ v j=false := by
  decide +kernel

/-- At one of the two depth-two primes, the same-side pair always exists.
The conjugated generator is chosen to match that pair. -/
private theorem corner_pair {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (po : p%2=1)
    {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {s : Fin 4} (corner : s.val<2) {x y : ℤ}
    (zero : (↑(p^2):ℤ) ∣ directions x y s)
    (inj : Function.Injective (fun j => |directions x y j|))
    {u v : Fin 3 → Bool}
    (fit : ∀ i, |offset (side P (u i)^4*side Q (v i)^4*R^2)| =
      |directions x y (retained s i)|) :
    CornerRestriction p Q := by
  have I : Function.Injective (fun i => (u i,v i)) := by
    intro i j eq
    have rr : ∀ s : Fin 4, Function.Injective (retained s) := by decide
    apply rr s
    apply inj
    change |directions x y (retained s i)| = |directions x y (retained s j)|
    change (u i,v i)=(u j,v j) at eq
    have hu : u i=u j := congrArg Prod.fst eq
    have hv : v i=v j := congrArg Prod.snd eq
    rw [← fit i, ← fit j, hu, hv]
  obtain ⟨i,j,hi,hv,hw⟩ := repeated_side u v I
  let P' := star (side P (u i))
  have NP' : normZ P'=p := by
    dsimp [P']
    cases u i <;> simp [side, normZ_star, NP]
  have z : (directions x y s : ZMod (p^2))=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr zero
  have A := pm_cast (A:=ZMod (p^2)) (fit i)
  have B := pm_cast (A:=ZMod (p^2)) (fit j)
  have E := pm_comp A (pm_comp (corner_pm corner z i j) (pm_flip B))
  rw [← hi, hv, hw] at E
  obtain ⟨C,H⟩ := pair_reduction hp hr pr po NP' NR (by simpa [P',side] using E)
  exact corner_bound hp hq pq po NQ C H

/-- The arithmetic obstruction for both square-prime rows of a physical
grid. The third row is extreme in the three retained columns. -/
theorem grid_excluded {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i) (rep : Represents a depths I x y)
    {s : Fin 4} (corner : s.val<2) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3)
    (rExt : ∀ j, j≠s → I j 2=0 ∨ I j 2=2) :
    False := by
  have unique (i : Fin 3) := CubedContent.single_interior H prim sq N rep i
  have ext0 (j : Fin 4) (ne : j≠s) : I j 0=0 ∨ I j 0=4 := by
    have b : I j 0≤4 := bound j 0
    by_contra! h
    exact ne (unique 0 j s ⟨by omega,show I j 0<4 by omega⟩
      ⟨by omega,show I s 0<4 by omega⟩)
  have ext1 (j : Fin 4) (ne : j≠s) : I j 1=0 ∨ I j 1=4 := by
    have b : I j 1≤4 := bound j 1
    by_contra! h
    exact ne (unique 1 j s ⟨by omega,show I j 1<4 by omega⟩
      ⟨by omega,show I s 1<4 by omega⟩)
  have away : ∀ (s : Fin 4) (i : Fin 3), retained s i ≠ s := by decide
  have pick (i : Fin 3) : ∃ t u : Bool,
      |offset (side (a 0) t ^ 4 * side (a 1) u ^ 4 * (a 2)^2)| =
      |directions x y (retained s i)| := by
    let j := retained s i
    obtain ⟨t,u,E⟩ := oriented (P:=a 0) (Q:=a 1) (R:=a 2)
      (ext0 j (away s i)) (ext1 j (away s i)) (rExt j (away s i))
    exact ⟨t,u,E.trans (rep j)⟩
  choose t u F using pick
  have both : ((p 0:ℤ)*(p 1:ℤ))^2 ∣ directions x y s := by
    have D := shared_offset_dvd (W:=block (a 2) 2 (I s 2)) (N 0) (N 1) sp sq'
    have E := abs_eq_abs.mp (rep s).symm
    rcases E with h | h <;> rw [h]
    · exact D
    · exact dvd_neg.mpr D
  have pd : (↑(p 0 ^ 2):ℤ) ∣ directions x y s := by
    push_cast
    exact (by rw [mul_pow]; exact dvd_mul_right _ _ : (p 0:ℤ)^2 ∣ ((p 0:ℤ)*(p 1:ℤ))^2).trans both
  have qd : (↑(p 1 ^ 2):ℤ) ∣ directions x y s := by
    push_cast
    exact (by rw [mul_pow]; exact dvd_mul_left _ _ : (p 1:ℤ)^2 ∣ ((p 0:ℤ)*(p 1:ℤ))^2).trans both
  have inj := (MagicNumbers.magnitudes_of_fits distinct (w:=fun j => fullWord a depths (I j))
    ⟨Or.inl ⟨rep 0,rep 1⟩,Or.inl ⟨rep 2,rep 3⟩⟩).2
  have inj' : Function.Injective (fun j => |directions x y j|) := fun i j E =>
    inj ((rep i).trans (E.trans (rep j).symm))
  have ne {i j : Fin 3} (n : i≠j) : p i≠p j := fun eq => n (H.different eq)
  have po (i : Fin 3) : p i%2=1 := by
    have m := primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
    omega
  have SW (i : Fin 3) : |offset (side (a 1) (u i)^4 * side (a 0) (t i)^4 * (a 2)^2)| =
      |directions x y (retained s i)| := by
    rw [mul_comm (side (a 1) (u i)^4)]
    exact F i
  apply restrictions_excluded (H.prime 0) (H.prime 1) (ne (by decide)) (po 0) (po 1) (N 0) (N 1)
  · exact corner_pair (H.prime 0) (H.prime 1) (H.prime 2) (ne (by decide)) (ne (by decide))
      (po 0) (N 0) (N 1) (N 2) corner pd inj' F
  · exact corner_pair (H.prime 1) (H.prime 0) (H.prime 2) (ne (by decide)) (ne (by decide))
      (po 1) (N 1) (N 0) (N 2) corner qd inj' SW

/-- Exclusion on the original integer square with all eight magic lines. -/
theorem square_excluded {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s : Fin 4} (corner : s.val<2) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3)
    (rExt : ∀ j, j≠s → I j 2=0 ∨ I j 2=2) :
    False := by
  have root : e = p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 1 := H.center
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center root
    (H.prime 0) (H.prime 1) (H.prime 2) (by decide)
  let x := g 0 0 - g 1 1
  let y := g 0 2 - g 1 1
  have board : g = grid ((e:ℤ)^2) x y := ((lines_iff g line).mp lines).2.trans
    (congrArg (fun m => grid m x y) center)
  exact grid_excluded H (x:=x) (y:=y) (by rwa [← board]) (by rwa [← board])
    (by rwa [← board]) N bound rep corner sp sq' rExt

#print axioms corner_pair
#print axioms grid_excluded
#print axioms square_excluded
end ThreePrimeResidual.DoubleInterior

