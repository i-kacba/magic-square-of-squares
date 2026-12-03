import MagicSquareResearch.ThreeBlockBinaryOrbit
import MagicSquareResearch.GlobalQuartetFactors
import MagicSquareResearch.GlobalQuartetRank
import MagicSquareResearch.ThreePrimeBinaryCornerSquare
import MagicSquareResearch.ThreePrimeBinaryCornerMixed
import MagicSquareResearch.BinaryTraceDescentIdealClasses

/-! No binary fit of three arbitrary primitive, odd, norm-coprime blocks. -/
namespace ThreePrimeResidual.Physical.Binary.ThreeCompositeRowTypes

open MagicSquareCenter GlobalQuartet

private theorem projects_neg_offset {z : ℂˣ} {x : ℚ} (P : Projects z x) :
    Projects z (-x) := by
  obtain ⟨r,H,U|U⟩ := P
  · exact ⟨-r,by simpa only [neg_sq] using H,Or.inr (by simpa [phase,add_comm] using U)⟩
  · exact ⟨-r,by simpa only [neg_sq] using H,Or.inl (by simpa [phase,add_comm] using U)⟩

/-- If all entries are extreme, the four physical phases require four
rows even when the generators are composite. -/
private theorem all_extreme_impossible {A : Fin 3 → G} (B : Blocks A) {M : Matrix3}
    {m x y : ℤ} (distinct : (grid m x y).Injective2) (S : ThreeBlock.Aligned A M x y)
    (pure : ∀ j i, M j i≠1) : False := by
  classical
  have a0 (i) := EFEComposite.nonzero_of_norm_gt (B.big i)
  let g (i : Fin 3) := Units.mk0 (gaussPhase (A i)^2) (pow_ne_zero _ (gaussPhase_ne_zero (a0 i)))
  let s (i : Fin 3) (j : Fin 4) := decide (M j i=2)
  have factor (j : Fin 4) (i : Fin 3) :
      gaussPhase (part (A i) (M j i))=((g i ^ signInt (s i j):ℂˣ):ℂ) := by
    have choices : M j i=0 ∨ M j i=2 :=
      (by decide : ∀ t : Digit, t≠1 → t=0 ∨ t=2) _ (pure j i)
    rcases choices with h|h <;> simp [h,s,g,part,signInt,gaussPhase_pow,gaussPhase_star,inv_pow]
  have phase_eq (j : Fin 4) :
      gaussPhase (value A (M j))=((signedPhase g (fun i => s i j):ℂˣ):ℂ) := by
    simp only [value,gaussPhase_mul,signedPhase,Fin.prod_univ_three,Units.val_mul,factor]
  let e := (total A).natAbs
  have pos : 0<total A := mul_pos (mul_pos (by have := B.big 0; omega) (by have := B.big 1; omega))
    (by have := B.big 2; omega)
  have ep : 0<e := Int.natAbs_pos.mpr pos.ne'
  let X := (x:ℚ)/(e:ℚ)^2
  let Y := (y:ℚ)/(e:ℚ)^2
  have E : (e:ℚ)^2≠0 := pow_ne_zero _ (by exact_mod_cast ep.ne')
  have coord (j : Fin 4) : ![X,Y,X+Y,X-Y] j = (directions x y j:ℚ)/(e:ℚ)^2 := by
    fin_cases j <;> simp [X,Y,directions,add_div,sub_div]
  have F : Fits (fun j => value A (M j)) x y := ⟨Or.inl ⟨S 0,S 1⟩,Or.inl ⟨S 2,S 3⟩⟩
  obtain ⟨nz,inj⟩ := MagicNumbers.magnitudes_of_fits distinct F
  have nzD (j : Fin 4) : directions x y j≠0 := fun h =>
    nz j (abs_eq_zero.mp ((S j).trans (by simp [h])))
  have injD : Function.Injective fun j => |directions x y j| := fun i j eq =>
    inj ((S i).trans (eq.trans (S j).symm))
  have NZ (j : Fin 4) : ![X,Y,X+Y,X-Y] j ≠ 0 := by
    rw [coord]
    exact div_ne_zero (by exact_mod_cast nzD j) E
  have INJ : Function.Injective fun j : Fin 4 => |![X,Y,X+Y,X-Y] j| := by
    intro i j eq
    simp only [coord,abs_div,←Int.cast_abs,div_left_inj' (abs_ne_zero.mpr E)] at eq
    exact injD (by exact_mod_cast eq)
  have P (j : Fin 4) : Projects (signedPhase g (fun i => s i j)) (![X,Y,X+Y,X-Y] j) := by
    rw [coord]
    let w := value A (M j)
    have N : w.norm.natAbs=e^2 := by
      have n : w.norm=(total A)^2 := (normZ_eq w).symm.trans (value_norm ..)
      rw [n,Int.natAbs_pow]
    have raw : Projects (signedPhase g (fun i => s i j)) ((offset w:ℚ)/(e:ℚ)^2) := by
      obtain ⟨t,c,l⟩ := integer_phase_projects ep N (d:=offset w) (by rw [offset,pow_two])
      refine ⟨t,c,?_⟩
      change gaussPhase w=phase t _ ∨ gaussPhase w= -phase t _ at l
      rwa [←phase_eq]
    rcases abs_eq_abs.mp (S j).symm with h|h
    · simpa only [h] using raw
    · simpa only [h,Int.cast_neg,neg_div] using projects_neg_offset raw
  have many := (extreme_matrix_rank g s NZ INJ P).2
  norm_num at many

/-- Any three blocks satisfying the general block axioms give an impossible
physical fit when each row has at most one balanced entry. -/
theorem blocks_excluded {A : Fin 3 → G} (B : Blocks A) {M : Matrix3} {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (S : ThreeBlock.Aligned A M x y)
    (single : ∀ i, AtMostOne (fun j => M j i=1)) : False := by
  by_cases star : ∃ j i, M j i=1
  · obtain ⟨n,h,_,F⟩ := ThreeBlock.named_fit S
      (ThreeBlock.physical_orbit_of_balanced B distinct S single star)
    have B' := reordered_blocks B h
    have H := class_in_four B' distinct F
    simp only [remaining,List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl|rfl|rfl|rfl
    · exact two_full_corner_excluded B' distinct F
    · exact corner_mixed_excluded B' distinct F
    · exact two_full_edge_excluded B' distinct F
    · exact Last.Composite.excluded_by_cubic_descent B' distinct F
  · push Not at star
    exact all_extreme_impossible B distinct S star

#print axioms blocks_excluded
end ThreePrimeResidual.Physical.Binary.ThreeCompositeRowTypes
