import MagicSquareResearch.FourPrimeSquarefreeIncidence

/-! The mod-three rank test on the very same four Gaussian rows in the physical signature. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter GlobalQuartet

def pureSign (M : Signature) (j i : Fin 4) := signInt (decide (M j i=2))

private theorem projects_neg_offset {z : ℂˣ} {a : ℚ} (h : Projects z a) : Projects z (-a) := by
  obtain ⟨x,n,l|l⟩ := h
  · exact ⟨-x,by simpa only [neg_sq] using n,Or.inr (by simpa [phase,add_comm] using l)⟩
  · exact ⟨-x,by simpa only [neg_sq] using n,Or.inl (by simpa [phase,add_comm] using l)⟩

theorem unit_rank {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (pure : ∀ j i, M j i≠1) :
    LinearIndependent (ZMod 3) (fun j i => (pureSign M j i : ZMod 3)) := by
  classical
  have a0 (i) : a i≠0 := by
    intro eq
    have N := A.norm i
    rw [eq] at N
    exact (H.prime i).ne_zero (by exact_mod_cast (show (0:ℤ)=p i from N).symm)
  let g (i : Fin 4) := Units.mk0 (gaussPhase (a i)^2) (pow_ne_zero _ (gaussPhase_ne_zero (a0 i)))
  let s := fun i j => decide (M j i=2)
  have phase_eq (j) : gaussPhase (word a (M j))=(signedPhase g (fun i => s i j):ℂˣ) := by
    rw [word,gaussPhase_prod,signedPhase,Units.coe_prod]
    apply Finset.prod_congr rfl
    intro i _
    have choices : M j i=0 ∨ M j i=2 := (by decide : ∀ t : Digit, t≠1 → t=0 ∨ t=2) _ (pure j i)
    rcases choices with h|h <;> simp [h,s,g,part,signInt,gaussPhase_pow,gaussPhase_star,inv_pow]
  let X := (x:ℚ)/(e:ℚ)^2
  let Y := (y:ℚ)/(e:ℚ)^2
  have E : (e:ℚ)^2≠0 := pow_ne_zero _ (by exact_mod_cast H.pos.ne')
  have coord (j : Fin 4) : ![X,Y,X+Y,X-Y] j = (directions x y j:ℚ)/(e:ℚ)^2 := by
    fin_cases j <;> simp [X,Y,directions,add_div,sub_div]
  obtain ⟨nz,inj⟩ := MagicNumbers.magnitudes_of_fits distinct S.fits
  have nzD j : directions x y j≠0 := fun h => nz j (abs_eq_zero.mp ((S j).trans (by simp [h])))
  have injD : Function.Injective fun j => |directions x y j| := fun i j eq =>
    inj ((S i).trans (eq.trans (S j).symm))
  apply mod_three_independence g s (a:=X) (b:=Y)
  · intro j; rw [coord]; exact div_ne_zero (by exact_mod_cast nzD j) E
  · intro i j eq
    simp only [coord,abs_div,←Int.cast_abs,div_left_inj' (abs_ne_zero.mpr E)] at eq
    exact injD (by exact_mod_cast eq)
  · intro j
    rw [coord]
    let w := word a (M j)
    have N : w.norm.natAbs=e^2 := by
      have n := word_norm H A (M j)
      rw [normZ_eq] at n
      simpa only [Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs n
    have raw : Projects (signedPhase g (fun i => s i j)) ((offset w:ℚ)/(e:ℚ)^2) := by
      obtain ⟨t,c,l⟩ := integer_phase_projects H.pos N (d:=offset w) (by rw [offset,pow_two])
      refine ⟨t,c,?_⟩
      change gaussPhase w=phase t _ ∨ gaussPhase w= -phase t _ at l
      rwa [←phase_eq]
    rcases abs_eq_abs.mp (S j).symm with h|h
    · simpa only [h] using raw
    · simpa only [h,Int.cast_neg,neg_div] using projects_neg_offset raw

#print axioms unit_rank
end ThreePrimeResidual.Physical.Binary.FourPrime
