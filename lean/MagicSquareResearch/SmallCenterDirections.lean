import MagicSquareResearch.GlobalQuartetGrid

/-! The three split primes below 29 force a vanishing direction on reduction.
For 5 and 13 the direction must be a corner. -/
namespace MagicSquareCenter

private def Four (p : ℕ) (u v : ZMod p) : Prop :=
  IsSquare u ∧ IsSquare v ∧ IsSquare (u+v) ∧ IsSquare (u-v)

private theorem four_mod {p e : ℕ} {a b : ℤ} (pe : p ∣ e)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : Four p a b := by
  have E : (e:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr pe
  have cell (i j : Fin 3) : IsSquare ((grid ((e:ℤ)^2) a b i j : ℤ):ZMod p) := by
    obtain ⟨_,r,hr⟩ := hs i j
    rw [hr,Int.cast_pow]
    exact IsSquare.sq _
  exact ⟨by simpa [grid,E] using cell 0 0,by simpa [grid,E] using cell 0 2,
    by simpa [grid,E] using cell 2 1,by simpa [grid,E] using cell 1 2⟩

private theorem t5 : ∀ u v : ZMod 5, Four 5 u v → u=0 ∨ v=0 := by
  unfold Four IsSquare
  decide +kernel

private theorem t13 : ∀ u v : ZMod 13, Four 13 u v → u=0 ∨ v=0 := by
  unfold Four IsSquare
  decide +kernel

private theorem t17 : ∀ u v : ZMod 17, Four 17 u v → u=0 ∨ v=0 ∨ u+v=0 ∨ u-v=0 := by
  unfold Four IsSquare
  decide +kernel

private theorem corner_divisor {p e : ℕ} {a b : ℤ} (pe : p ∣ e)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (table : ∀ u v : ZMod p, Four p u v → u=0 ∨ v=0) :
    (p:ℤ) ∣ a ∨ (p:ℤ) ∣ b := by
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using table a b (four_mod pe hs)

/-- For either center divisor a vanishing corner is mandatory. -/
theorem small_center_corner {p e : ℕ} {a b : ℤ} (hp : p=5 ∨ p=13) (pe : p ∣ e)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    (p:ℤ) ∣ a ∨ (p:ℤ) ∣ b := by
  rcases hp with rfl|rfl
  · exact corner_divisor pe hs t5
  · exact corner_divisor pe hs t13

theorem seventeen_direction {e : ℕ} {a b : ℤ} (pe : 17 ∣ e)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    (17:ℤ) ∣ a ∨ (17:ℤ) ∣ b ∨ (17:ℤ) ∣ a+b ∨ (17:ℤ) ∣ a-b := by
  simpa only [←Int.cast_add,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
    using t17 a b (four_mod pe hs)

theorem all_coprime_prime_lower_bound {p e : ℕ} {a b : ℤ} (hp : p.Prime) (pe : p ∣ e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (cop : ∀ j, (directions a b j).natAbs.Coprime e) : 29≤p := by
  by_contra! h
  have h4 := primitive_center_prime_mod_four hp pe prim hs
  have small : p=5 ∨ p=13 ∨ p=17 := by
    have list : ∀ i : Fin 29, i.val.Prime → i.val%4=1 → i.val=5 ∨ i.val=13 ∨ i.val=17 := by decide +kernel
    exact list ⟨p,h⟩ hp h4
  have avoid (j : Fin 4) : ¬ (p:ℤ) ∣ directions a b j := by
    intro hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,by simpa using Int.natAbs_dvd_natAbs.mpr hd,pe⟩) (cop j)
  have ha := avoid 0
  have hb := avoid 1
  have hc := avoid 2
  have hd := avoid 3
  simp [directions] at ha hb hc hd
  rcases small with hp5|hp13|rfl
  · exact (small_center_corner (Or.inl hp5) pe hs).elim ha hb
  · exact (small_center_corner (Or.inr hp13) pe hs).elim ha hb
  · rcases seventeen_direction pe hs with H|H|H|H <;> contradiction

#print axioms small_center_corner
#print axioms seventeen_direction
#print axioms all_coprime_prime_lower_bound
end MagicSquareCenter
