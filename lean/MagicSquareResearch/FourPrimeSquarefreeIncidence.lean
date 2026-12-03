import MagicSquareResearch.FourPrimeSquarefreeWords
import MagicSquareResearch.SmallCenterDirections

/-! Exact star incidence, exceptional columns and collisions in a four-row physical signature. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter MagicSquares.Witness

private theorem extreme_unit {e p a} (H : Support e p) (A : Factors p a) (v : Col) (i : Fin 4)
    (h : v i = 0) : ¬(p i:ℤ) ∣ offset (word a v) := by
  obtain ⟨C⟩ := component (H.prime i) (A.odd i) (A.norm i)
  have unit : IsUnit (C.f (word a v)) := by
    rw [word,map_prod,IsUnit.prod_univ_iff]
    intro l
    by_cases eq : i=l
    · subst l
      simpa [part,h] using C.other.pow 2
    · obtain ⟨u,b⟩ := norm_units (H.prime i) (H.prime l) (fun t => eq (H.different t)) (A.norm l) C.f
      generalize v l=d
      fin_cases d <;> simp [part,u,b]
  have zero : C.f (star (word a v))=0 := by
    rw [←flip_word,word,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [h,complement,part] using C.kill)
  have ud : IsUnit (diff C.f (word a v)) := by simpa [diff,zero] using unit.pow 2
  rw [diff_eq] at ud
  let _ : Fact (1 < (p i)^2) := ⟨one_lt_pow₀ (H.prime i).one_lt (by decide)⟩
  have scalar := isUnit_of_mul_isUnit_right ud
  rintro ⟨t,tv⟩
  rw [tv,Int.cast_mul,Int.cast_natCast] at scalar
  have up : IsUnit (p i:ZMod ((p i)^2)) := isUnit_of_mul_isUnit_left scalar
  exact ((ZMod.isUnit_natCast_iff_not_dvd_pow (H.prime i) (d:=2) (by decide) (a:=p i)).mp up) (dvd_refl _)

theorem balanced_iff {e p a} (H : Support e p) (A : Factors p a) {M : Signature} {x y : ℤ}
    (S : Aligned a M x y) (i j : Fin 4) : M j i=1 ↔ (p i:ℤ) ∣ directions x y j := by
  have mag : (p i:ℤ) ∣ directions x y j ↔ (p i:ℤ) ∣ offset (word a (M j)) := by
    rcases abs_eq_abs.mp (S j) with eq|eq <;> simp [eq]
  rw [mag]
  constructor
  · intro h
    have d : (p i:G) ∣ part (a i) (M j i) := by
      rw [h,←Int.cast_natCast,←A.norm,normZ_eq,Zsqrtd.norm_eq_mul_conj]
      exact dvd_refl _
    exact (dvd_pow_self _ (by decide : 2≠0)).trans
      (FullPrime.rational_square_divides_offset (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))))
  · intro div
    by_contra ne
    have cases' : ∀ t : Digit, t≠1 → t=0 ∨ complement t=0 := by decide
    rcases cases' _ ne with h|h
    · exact extreme_unit H A _ _ h div
    · apply extreme_unit H A (fun l => complement (M j l)) i h
      rw [flip_word]
      simpa [offset,←star_pow,Zsqrtd.im_star] using div

theorem unique_in_row {e p a} (H : Support e p) (A : Factors p a) {M : Signature} {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (S : Aligned a M x y) (i : Fin 4) :
    AtMostOne (fun j => M j i=1) := by
  intro l j a b
  by_contra ne
  exact no_two_directions (H.prime i) (by have := A.odd i; omega) ne
    (primitive_center_prime_not_dvd_both_offsets prim (H.prime i) (H.dvd i))
    ⟨(balanced_iff H A S i l).mp a,(balanced_iff H A S i j).mp b⟩

theorem all_unit_iff {e p a} (H : Support e p) (A : Factors p a) {M : Signature} {x y : ℤ}
    (S : Aligned a M x y) : (∀ j i, M j i≠1) ↔ ∀ j, (directions x y j).natAbs.Coprime e := by
  constructor
  · intro pure j
    by_contra fail
    obtain ⟨s,hs,d,se⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    rw [H.center] at se
    obtain ⟨i,_,div⟩ := (hs.prime.dvd_finsetProd_iff p).mp se
    have eq := (Nat.prime_dvd_prime_iff_eq hs (H.prime i)).mp div
    subst s
    exact pure j i ((balanced_iff H A S i j).mpr (Int.natCast_dvd.mpr d))
  · intro cop j i h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p i,H.prime i,
      Int.natCast_dvd.mp ((balanced_iff H A S i j).mp h),H.dvd i⟩) (cop j)

/-- Equality or global conjugacy of columns already repeats an absolute displacement. -/
theorem separated {a M x y} (S : Aligned a M x y) {m : ℤ} (distinct : (grid m x y).Injective2)
    {i j : Fin 4} (eq : M i=M j ∨ M i=fun l => complement (M j l)) : i=j := by
  apply (MagicNumbers.magnitudes_of_fits distinct S.fits).2
  change |offset (word a (M i))| = |offset (word a (M j))|
  rcases eq with eq|eq <;> rw [eq]
  rw [flip_word]
  simp [offset,←star_pow,Zsqrtd.im_star]

#print axioms balanced_iff
#print axioms all_unit_iff
#print axioms separated
end ThreePrimeResidual.Physical.Binary.FourPrime
