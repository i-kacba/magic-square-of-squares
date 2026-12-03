import MagicSquareResearch.CenterPrimeGrid
import MagicSquareResearch.CenterPrimeLocalAll

/-! Exact prime support for a common integral local model at the center divisors. -/
namespace MagicSquareCenter.PrimeSlopes

private theorem two_units (x y : ZMod 2) : x=0 ∨ y=0 ∨ x+y=0 := by
  revert x y
  decide +kernel

/-- This obstruction only uses reduction of the cells modulo one center prime. -/
theorem center_prime_of_residues {e p : ℕ} [Fact p.Prime] {a b : ℤ} (pe : p ∣ e)
    (cop : ∀ k, (directions a b k).natAbs.Coprime e)
    (sq : ∀ i j, IsSquare ((grid ((e:ℤ)^2) a b i j : ℤ) : ZMod p)) :
    p%4=1 ∧ 29≤p := by
  have E : (e:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr pe
  have nz (k : Fin 4) : ((directions a b k : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Fact.out,by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr H,pe⟩) (cop k)
  have au : (a:ZMod p)≠0 := by simpa [directions] using nz 0
  have bu : (b:ZMod p)≠0 := by simpa [directions] using nz 1
  have pu : (a:ZMod p)+b≠0 := by simpa [directions] using nz 2
  have mu : (a:ZMod p)-b≠0 := by simpa [directions] using nz 3
  have odd : p≠2 := by
    rintro rfl
    rcases two_units a b with h|h|h <;> contradiction
  have sa : IsSquare (a:ZMod p) := by simpa [grid,E] using sq 0 0
  have sna : IsSquare (-(a:ZMod p)) := by simpa [grid,E] using sq 2 2
  have sn : IsSquare (-1:ZMod p) := by simpa [neg_div,au] using sna.div sa
  have hp4 := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp sn
  have mod2 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two odd)
  have split : p%4=1 := by omega
  have bq : IsSquare (b:ZMod p) := by simpa [grid,E] using sq 0 2
  have pq : IsSquare ((a:ZMod p)+b) := by simpa [grid,E] using sq 2 1
  have mq : IsSquare ((a:ZMod p)-b) := by simpa [grid,E] using sq 1 2
  let t : ZMod p := b/a
  have atb : (a:ZMod p)*t=b := by dsimp [t]; field_simp
  refine ⟨split,(exists_unit_iff split).mp ⟨t,?_⟩⟩
  apply (offset_chars_iff split ((char_one_iff _).mpr ⟨au,sa⟩) t).mp
  rw [atb]
  exact ⟨(char_one_iff _).mpr ⟨bu,bq⟩,(char_one_iff _).mpr ⟨mu,mq⟩,
    (char_one_iff _).mpr ⟨pu,pq⟩⟩

/-- With all four offsets prime to the center root, the obstruction from its
prime divisors is exact, even with positivity, primitivity and dyadic squares. -/
theorem exists_local_grid_iff {e : ℕ} (he : 1<e) :
    (∃ B, LocalGrid e B) ↔ ∀ p ∈ e.primeFactors, p%4=1 ∧ 29≤p := by
  refine ⟨?_,exists_local_grid he⟩
  rintro ⟨B,h⟩ p hp
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have pe := Nat.dvd_of_mem_primeFactors hp
  apply center_prime_of_residues pe h.coprime
  intro i j
  obtain ⟨r,hr⟩ := h.square_odd p pe i j
  refine ⟨PadicInt.toZMod r, ?_⟩
  simpa only [map_intCast,map_mul] using congrArg (PadicInt.toZMod (p:=p)) hr

#print axioms center_prime_of_residues
#print axioms exists_local_grid_iff
end MagicSquareCenter.PrimeSlopes
