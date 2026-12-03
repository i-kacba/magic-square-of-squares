import MagicSquareResearch.FourPrimeHadamard
import MagicSquareResearch.FourPrimeAllUnitEdges

/-! Transport the two square discriminants through every switch in class four. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit.Hadamard

open MagicSquareCenter
noncomputable section

def cornerPair (b : Fin 4 → G) : G := (b 0)^4*(b 1)^4
def cornerConjugatePair (b : Fin 4 → G) : G := (b 0)^4*star ((b 1)^4)
def edgePair (b : Fin 4 → G) : G := (b 2)^4*(b 3)^4
def edgeConjugatePair (b : Fin 4 → G) : G := (b 2)^4*star ((b 3)^4)

def pairedProjections (b : Fin 4 → G) : Fin 4 → ℤ :=
  projections (cornerPair b) (cornerConjugatePair b) (edgePair b) (edgeConjugatePair b)

def squareConditions (b : Fin 4 → G) : Prop :=
  IsSquare (discriminant (cornerPair b) (cornerConjugatePair b)) ∧
  IsSquare (discriminant (edgePair b) (edgeConjugatePair b))

private def standardWord (b : Fin 4 → G) (j : Fin 4) : G :=
  ∏ i, side (!(named 4 j i)) (b i)

private theorem side_mul (s : Bool) (x y : G) : side s (x*y)=side s x*side s y := by
  cases s <;> simp [side,star_mul,mul_comm]

private theorem side_pow_four (s : Bool) (z : G) : side s (z^4)=(side s z)^4 := by
  cases s <;> simp [side,star_pow]

private theorem side_product (s : Bool) (f : Fin 4 → G) :
    side s (∏ i, f i)=∏ i, side s (f i) := by
  simp only [Fin.prod_univ_four,side_mul]

private theorem standard_projection (b : Fin 4 → G) (j : Fin 4) :
    ((standardWord b j)^4).im=pairedProjections b j := by
  have E : named (4:Fin 5)=![![false,false,false,false],![false,false,true,true],
      ![false,true,false,true],![false,true,true,false]] := by decide
  fin_cases j <;>
    simp [standardWord,E,Fin.prod_univ_four,mul_pow,side,pairedProjections,projections,
      cornerPair,cornerConjugatePair,edgePair,edgeConjugatePair,star_mul,star_pow] <;> ring

private theorem abs_side (s : Bool) (z : G) : |(side s z).im|=|z.im| := by
  cases s <;> simp [side,Zsqrtd.im_star]

private theorem orient_column (n r c : Bool) (z : G) :
    side (n ^^ (r ^^ c)) z=side (!c) (side (!n) (side r z)) := by
  cases n <;> cases r <;> cases c <;> simp [side]

private theorem layout_permutation {f : Fin 4 → ℤ} {u : Fin 4} {x y : ℤ}
    (h : ∀ j, |f (cells u j)|=|directions x y j|) :
    ∃ X Y : ℤ, ∀ j, |f j|=|directions X Y j| := by
  fin_cases u
  · refine ⟨x,y,?_⟩
    intro j
    fin_cases j
    all_goals first | exact h 0 | exact h 1 | exact h 2 | exact h 3
  · refine ⟨x,-y,?_⟩
    intro j
    fin_cases j
    · exact h 0
    · simpa [cells,directions] using h 1
    · simpa [cells,directions,sub_eq_add_neg] using h 3
    · simpa [cells,directions,sub_neg_eq_add] using h 2
  · refine ⟨y,x,?_⟩
    intro j
    fin_cases j
    · exact h 1
    · exact h 0
    · simpa [cells,directions,add_comm] using h 2
    · simpa [cells,directions,abs_sub_comm] using h 3
  · refine ⟨y,-x,?_⟩
    intro j
    fin_cases j
    · exact h 1
    · simpa [cells,directions] using h 0
    · simpa [cells,directions,←sub_eq_add_neg,abs_sub_comm] using h 3
    · simpa [cells,directions,sub_neg_eq_add,add_comm] using h 2

/-- The factors are the actual prime generators, with a row permutation and
conjugation. Cell permutations and independent projection signs are preserved. -/
theorem physical_hadamard {e p a M x y} (H : Support e p) (A : Factors p a)
    (S : Aligned a M x y) (pure : ∀ j i, M j i≠1)
    (sw : Switched (signs M) 4) :
    ∃ (ρ : Equiv.Perm (Fin 4)) (b : Fin 4 → G) (X Y : ℤ),
      Factors (p ∘ ρ.symm) b ∧ (∀ i, ∃ s, b i=side s (a (ρ.symm i))) ∧
      (∀ j, |pairedProjections b j|=|directions X Y j|) ∧
      (∀ j, (pairedProjections b j).natAbs.Coprime e) ∧ squareConditions b := by
  obtain ⟨t,u,r,c,hs⟩ := sw
  have inj := permutations_valid.1 t
  let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective (primes t) ⟨inj,
    Finite.injective_iff_surjective.mp inj⟩
  let b i := side (r (ρ.symm i)) (a (ρ.symm i))
  have fact : Factors (p ∘ ρ.symm) b := ⟨fun i => (side_norm _ _).trans (A.norm _),
    fun i => A.odd _⟩
  have orient (j) : halfWord a (M j)=side (!c j) (standardWord b (cells u j)) := by
    unfold halfWord standardWord
    rw [side_product]
    rw [←Equiv.prod_comp ρ (fun i => side (!c j) (side (!(named 4 (cells u j) i)) (b i)))]
    apply Finset.prod_congr rfl
    intro i _
    change side (signs M j i) (a i)=side (!c j) (side (!(named 4 (cells u j) (ρ i))) (b (ρ i)))
    rw [hs j i]
    simp only [b,Equiv.symm_apply_apply]
    exact orient_column _ _ _ _
  have proj (j) : |pairedProjections b (cells u j)|=|directions x y j| := by
    have e : |((halfWord a (M j))^4).im|=|directions x y j| := by
      simpa only [offset,←halfWord_sq a (pure j),←pow_mul] using S j
    rw [orient j,←side_pow_four,abs_side,standard_projection] at e
    exact e
  have cop (j : Fin 4) : (pairedProjections b j).natAbs.Coprime e := by
    obtain ⟨k,rfl⟩ := Finite.injective_iff_surjective.mp (permutations_valid.2 u).1 j
    have E := congrArg Int.natAbs (proj k)
    simp only [Int.natAbs_abs] at E
    rw [E]
    exact (all_unit_iff H A S).mp pure k
  obtain ⟨X,Y,lay⟩ := layout_permutation proj
  have nonzero (i) : b i≠0 := by
    intro Z
    have N := fact.norm i
    rw [Z] at N
    exact (H.prime (ρ.symm i)).ne_zero (by exact_mod_cast (show (0:ℤ)=p (ρ.symm i) from N).symm)
  refine ⟨ρ,b,X,Y,fact,fun i => ⟨r (ρ.symm i),rfl⟩,lay,cop,?_⟩
  apply square_discriminants
  · exact mul_ne_zero (pow_ne_zero _ (nonzero 0)) (pow_ne_zero _ (nonzero 1))
  · exact mul_ne_zero (pow_ne_zero _ (nonzero 2)) (pow_ne_zero _ (nonzero 3))
  · simp only [cornerPair,cornerConjugatePair,normZ_mul,normZ_star]
  · simp only [edgePair,edgeConjugatePair,normZ_mul,normZ_star]
  · exact lay

/-- The actual primitive grid has either another class or the two square
discriminants in the class-four orientation of its Gaussian factors. -/
theorem square_hadamard_conditions {g : Fin 3 → Fin 3 → ℤ} {v : ℤ}
    (lines : Lines g v) (prim : Primitive g) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) {e : ℕ} {p : Fin 4 → ℕ}
    (center : g 1 1=(e:ℤ)^2) (H : Support e p)
    (units : ∀ j, (directions (g 0 0-g 1 1) (g 0 2-g 1 1) j).natAbs.Coprime e) :
    ∃ a M, Factors p a ∧ Aligned a M (g 0 0-g 1 1) (g 0 2-g 1 1) ∧
      (∀ j i, M j i≠1) ∧ (∃! n, Switched (signs M) n) ∧
      (Switched (signs M) 4 →
        ∃ (ρ : Equiv.Perm (Fin 4)) (b : Fin 4 → G),
          Factors (p ∘ ρ.symm) b ∧ (∀ i, ∃ s, b i=side s (a (ρ.symm i))) ∧
          squareConditions b) := by
  obtain ⟨a,M,A,S,pure,unique,_⟩ := square_catalogue lines prim distinct sq center H units
  refine ⟨a,M,A,S,pure,unique,?_⟩
  intro sw
  obtain ⟨ρ,b,_,_,fac,oriented,_,_,squares⟩ := physical_hadamard H A S pure sw
  exact ⟨ρ,b,fac,oriented,squares⟩

#print axioms physical_hadamard
#print axioms square_hadamard_conditions

end
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit.Hadamard

