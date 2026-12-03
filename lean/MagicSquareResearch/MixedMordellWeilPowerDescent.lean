import MagicSquareResearch.MixedMordellWeil
import MagicSquareResearch.MixedKummerPicardDescent

/-! A weak height bound with any uniform slope suffices after passing to
a sufficiently large power of the doubling map. -/
namespace MagicSquareCenter.MixedMordellWeil

open MixedCantorGeometry MixedCantorLog
open scoped Pointwise
noncomputable section

private def representatives (T P : AffinePicard) : ℕ → Set AffinePicard
  | 0 => {0}
  | n+1 => CosetRepresentatives T P + (fun x : AffinePicard => 2 • x) '' representatives T P n

private theorem representatives_finite (T P : AffinePicard) (n : ℕ) :
    (representatives T P n).Finite := by
  induction n with
  | zero => simp [representatives]
  | succ n ih =>
    exact Set.Finite.add (by simp [CosetRepresentatives]) (ih.image _)

private theorem representatives_zero (T P : AffinePicard) (n : ℕ) :
    0∈representatives T P n := by
  induction n with
  | zero => simp [representatives]
  | succ n ih =>
    exact Set.mem_add.mpr ⟨0,by simp [CosetRepresentatives],0,
      ⟨0,ih,by simp⟩,by simp⟩

private theorem representatives_cover {T P : AffinePicard} (hc : FourCosets T P) (n : ℕ) (x : AffinePicard) :
    ∃ t∈representatives T P n, ∃ y : AffinePicard, x=t+(2^n : ℕ) • y := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp [representatives],x,by simp⟩
  | succ n ih =>
    have step : ∃ t∈CosetRepresentatives T P, ∃ z : AffinePicard, x=t+2 • z := by
      obtain ⟨z,e⟩ := hc x
      rcases e with e|e|e|e
      · exact ⟨0,by simp [CosetRepresentatives],z,by simpa using e⟩
      · exact ⟨T,by simp [CosetRepresentatives],z,e⟩
      · exact ⟨P,by simp [CosetRepresentatives],z,e⟩
      · exact ⟨T+P,by simp [CosetRepresentatives],z,e⟩
    obtain ⟨t,ht,z,rfl⟩ := step
    obtain ⟨u,hu,y,rfl⟩ := ih z
    refine ⟨t+2 • u,Set.mem_add.mpr ⟨t,ht,2 • u,⟨u,hu,rfl⟩,rfl⟩,y,?_⟩
    rw [nsmul_add,add_assoc,pow_succ,←mul_nsmul]

private theorem doubling_iterate (C : ℝ)
    (lower : ∀ x, 4*kummerHeight x-C≤kummerHeight (2 • x)) (n : ℕ) :
    ∃ D : ℝ, ∀ x : AffinePicard, (4:ℝ)^n*kummerHeight x-D≤kummerHeight ((2^n : ℕ) • x) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨4*D+C,fun x => ?_⟩
    have S : ((2^(n+1) : ℕ) • x)=2 • ((2^n : ℕ) • x) := by
      rw [←mul_nsmul,pow_succ]
    rw [S,pow_succ (4:ℝ)]
    nlinarith only [hD x, lower ((2^n : ℕ) • x)]

/-- A fixed linear slope for all translations and bounded losses at each
translate suffice for strong descent, even if the slope exceeds four. -/
theorem moduleFinite_of_uniform_translation {T P : AffinePicard} (cosets : FourCosets T P)
    (C L : ℝ) (Lnonneg : 0≤L)
    (doublingLower : ∀ x, 4*kummerHeight x-C≤kummerHeight (2 • x))
    (translation : ∀ t : AffinePicard, ∃ D : ℝ, ∀ x,
      kummerHeight (t+x)≤L*kummerHeight x+D) : Module.Finite ℤ AffinePicard := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L (show (1:ℝ)<4 by norm_num)
  obtain ⟨E,hE⟩ := doubling_iterate C doublingLower n
  let S := representatives T P n
  let f : AffinePicard →+ AffinePicard := nsmulAddMonoidHom (2^n : ℕ)
  let c (t : AffinePicard) := (translation (-t)).choose
  obtain ⟨r,_,hr⟩ := S.exists_max_image c (representatives_finite T P n)
    ⟨0,representatives_zero T P n⟩
  let _ : Northcott kummerHeight := northcott_kummerHeight
  apply Module.Finite.iff_addGroup_fg.mpr
  refine AddGroup.fg_of_descent (f := f) (s := S) (h := kummerHeight) (c := max E (c r)) ?_ Lnonneg hn
    (representatives_finite T P n) ?_ ?_ ?_
  · intro U x hx
    obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
    exact U.nsmul_mem hy _
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨t,ht,y,e⟩ := representatives_cover cosets n x
    exact Set.mem_add.mpr ⟨t,ht,f y,⟨y,rfl⟩,e.symm⟩
  · intro t ht x
    have H := (translation (-t)).choose_spec (t+x)
    rw [neg_add_cancel_left] at H
    exact H.trans (add_le_add (le_refl _) ((hr t ht).trans (le_max_right E (c r))))
  · intro x
    have H := hE x
    change (4:ℝ)^n*kummerHeight x-max E (c r)≤kummerHeight ((2^n : ℕ) • x)
    exact (sub_le_sub_left (le_max_left E (c r)) _).trans H

/-- Power-of-two descent on the mixed curve uses its proved four cosets. -/
theorem moduleFinite_of_affine_translation (C L : ℝ) (Lnonneg : 0≤L)
    (doublingLower : ∀ x, 4*kummerHeight x-C≤kummerHeight (2 • x))
    (translation : ∀ t : AffinePicard, ∃ D : ℝ, ∀ x,
      kummerHeight (t+x)≤L*kummerHeight x+D) : Module.Finite ℤ AffinePicard :=
  moduleFinite_of_uniform_translation MixedKummerPicard.affine_four_cosets C L Lnonneg
    doublingLower translation

#print axioms moduleFinite_of_uniform_translation
#print axioms moduleFinite_of_affine_translation

end
end MagicSquareCenter.MixedMordellWeil

