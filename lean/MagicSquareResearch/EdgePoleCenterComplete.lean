import MagicSquareResearch.EdgePoleCenterGrid
import MagicSquareResearch.EdgePolePrimeMinimum
import MagicSquareResearch.FourOffsetNumerators

/-! Center support conditions discharging the full edge premise on a family of boards. -/

namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness.EdgeSieve

/-- On the primitive board the denominator is a unitary divisor of one
fifth of the center root. Its primes carry all the restrictions of the pole. -/
theorem primitive_pole_divisor {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) :
    ∃ f D : ℕ, e=5*f ∧ 1409≤D ∧ D∣f ∧ D.Coprime (f/D) ∧ ¬5∣f ∧
      (∀ p : ℕ, p.Prime → p∣f → p%8=1) ∧
      ∀ p : ℕ, p.Prime → p∣D → PolePrime p ∧ 1409≤p ∧ D.factorization p=f.factorization p := by
  obtain ⟨f,D,rfl,big,dvd,allD⟩ := center_pole_divisor he inj sq pair fixed
  have fp : 0<f := by omega
  have den := primitive_edge_den fp prim sq pair fixed
  obtain ⟨mod8,f5⟩ := primitive_fifth_support fp prim sq pair fixed
  have exactD (p) (hp : p.Prime) (hd : p∣D) : D.factorization p=f.factorization p := by
    have H := (allD p hp hd).2
    rw [den,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at H
    omega
  let P := D.minFac
  have pp := Nat.minFac_prime (show D≠1 by omega)
  have pd := Nat.minFac_dvd D
  have minP := pole_prime_minimum pp (allD P pp pd).1
  refine ⟨f,D,rfl,minP.trans (Nat.le_of_dvd (by omega) pd),dvd,?_,f5,mod8,
    fun p hp hd => ⟨(allD p hp hd).1,pole_prime_minimum hp (allD p hp hd).1,exactD p hp hd⟩⟩
  apply Nat.coprime_of_dvd'
  intro p hp hd hq
  have qpos := Nat.div_pos (Nat.le_of_dvd fp dvd) (show 0<D by omega)
  have h := hp.factorization_pos_of_dvd qpos.ne' hq
  rw [Nat.factorization_div dvd,Finsupp.tsub_apply,exactD p hp hd] at h
  omega

/-- The arithmetic restriction which suffices for the four-numerator
theorem on every scale. The full rank-one disk premise is unnecessary here. -/
def HasPoleFactor (e : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ PolePrime p ∧ 1409≤p ∧ 5*p∣e

private theorem pole_of_edge {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) : HasPoleFactor e := by
  obtain ⟨f,D,rfl,big,dvd,pr⟩ := center_pole_divisor he inj sq pair fixed
  let p := D.minFac
  have pp := Nat.minFac_prime (show D≠1 by omega)
  have pd := Nat.minFac_dvd D
  have res := (pr p pp pd).1
  exact ⟨p,pp,res,pole_prime_minimum pp res,Nat.mul_dvd_mul_left 5 (pd.trans dvd)⟩

theorem four_large_primes_of_center {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (no : ¬HasPoleFactor e ∨ (Primitive g ∧
      ¬∃ f : ℕ, e=5*f ∧ ¬5∣f ∧ ∀ p : ℕ, p.Prime → p∣f → p%8=1)) (j : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧
      p∣|(directions (g 0 0-g 1 1) (g 0 2-g 1 1) j:ℚ)/(e:ℚ)^2|.num.natAbs := by
  let a := g 0 0-g 1 1
  let b := g 0 2-g 1 1
  have he : 0<e := by
    have pos := (sq 1 1).1
    rw [center] at pos
    by_contra! h
    have z : e=0 := by omega
    simp [z] at pos
  have normal : g=grid ((e:ℤ)^2) a b := by
    calc g = grid (g 1 1) a b := ((lines_iff g s).mp lines).2
         _ = _ := by rw [center]
  have inj : (grid ((e:ℤ)^2) a b).Injective2 := normal ▸ distinct
  have squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j) := by rw [←normal]; exact sq
  have excluded (u w : ℤ) (pair : EdgePair a b u w) : ¬ |normalizedCorner e u|=24/25 := by
    intro fixed
    rcases no with nope|⟨prim,nope⟩
    · exact nope (pole_of_edge he inj squares pair fixed)
    · obtain ⟨f,D,ef,_,_,_,f5,mods,_⟩ :=
        primitive_pole_divisor he inj squares (normal ▸ prim) pair fixed
      exact nope ⟨f,ef,f5,mods⟩
  apply MagicSquareCorner.four_offset_large_prime_of_edge_exclusion he inj squares
  rintro (edge|edge)
  · apply excluded (a+b) (a-b) (Or.inl ⟨rfl,rfl⟩)
    simpa [normalizedCorner,add_div] using edge
  · apply excluded (a-b) (a+b) (Or.inr ⟨rfl,rfl⟩)
    simpa [normalizedCorner,sub_div] using edge

#print axioms primitive_pole_divisor
#print axioms four_large_primes_of_center
end MagicSquareCenter.EdgePole
