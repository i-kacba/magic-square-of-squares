import MagicSquareResearch.MixedFullRowCyclotomicLocal
import MagicSquareResearch.SquarefreeDoublePairRows

/-! The two full row types of the oriented 1122 pattern, with arbitrary prime multiplicities per type. -/
namespace MagicSquareCenter.MixedFullRow
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary SquarefreeDoublePair
open ThreePrimeResidual.EFERunge

variable {ι : Type*} [Fintype ι]

/-- Sorted, squared Gaussian words, with the physical projection signs restored. -/
def cell (A : ι → G) (tag : ι → Fin 4) (sign : Fin 4 → Bool) (j : Fin 4) : G :=
  let w := ∏ i, (part (A i) (pattern j (tag i)))^2
  if sign j then w else -w

/-- Swap each pair independently, putting the physical corner first in that pair. -/
def light (b : Bool) : Fin 4 := if b then 1 else 0
def heavy (b : Bool) : Fin 4 := if b then 3 else 2

def sameSide (lo hi : Bool) (t : Fin 4) : Bool :=
  decide (pattern (light lo) t = pattern (heavy hi) t)

theorem assignment (lo hi : Bool) :
    sameSide lo hi 2 = decide (lo=hi) ∧ sameSide lo hi 3 = decide (lo≠hi) := by
  cases lo <;> cases hi <;> decide

private theorem factor_relation (z : G) (t : Fin 4) (lo hi : Bool) :
    let w := fun j => (part z (pattern j t))^2
    w (light (!lo)) * w (heavy (!hi))^2 = star (w (light lo)) * (star (w (heavy hi)))^2 := by
  fin_cases t <;> cases lo <;> cases hi <;>
    simp [part,pattern,light,heavy,star_pow,star_mul] <;> ring

/-- The oriented unsigned words satisfy both product identities under pair permutations. -/
theorem unsigned_relation (A : ι → G) (tag : ι → Fin 4) (l h : Bool) :
    let w := cell A tag (fun _ => true)
    w (light (!l))*w (heavy (!h))^2=star (w (light l))*(star (w (heavy h)))^2 := by
  simp only [cell,if_true,star_prod,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact factor_relation (A i) (tag i) l h

/-- Positive branch: the two signs multiplying the light words agree.
Heavy signs disappear in the multiplicative identities but are retained in the edge equations. -/
def ofCells (A : ι → G) (tag : ι → Fin 4) (sign : Fin 4 → Bool) (lo hi : Bool)
    (pos : sign (light lo)=sign (light (!lo)))
    (sum : (cell A tag sign (heavy (!hi))).im=(cell A tag sign (heavy hi)).im+(cell A tag sign (light lo)).im)
    (diff : (cell A tag sign (light (!lo))).im=(cell A tag sign (heavy hi)).im-(cell A tag sign (light lo)).im) :
    MixedWords := by
  let w (j : Fin 4) := ∏ i, (part (A i) (pattern j (tag i)))^2
  have rel (l h : Bool) : w (light (!l))*w (heavy (!h))^2=star (w (light l))*(star (w (heavy h)))^2 := unsigned_relation A tag l h
  refine ⟨_,_,_,_,sum,diff,?_,?_⟩
  · have H := rel lo hi
    change (if sign (light (!lo)) then w _ else -w _) * (if sign (heavy (!hi)) then w _ else -w _)^2 =
      star (if sign (light lo) then w _ else -w _) * (star (if sign (heavy hi) then w _ else -w _))^2
    rw [←pos]
    cases sign (light lo) <;> cases sign (heavy hi) <;> cases sign (heavy (!hi)) <;>
      simpa only [Bool.false_eq_true,if_false,if_true,neg_sq,star_neg,neg_mul,neg_inj] using H
  · have J := (rel (!lo) hi).symm
    simp only [Bool.not_not] at J
    change star (if sign (light (!lo)) then w _ else -w _) * (star (if sign (heavy hi) then w _ else -w _))^2 =
      (if sign (light lo) then w _ else -w _) * (if sign (heavy (!hi)) then w _ else -w _)^2
    rw [←pos]
    cases sign (light lo) <;> cases sign (heavy hi) <;> cases sign (heavy (!hi)) <;>
      simpa only [Bool.false_eq_true,if_false,if_true,neg_sq,star_neg,neg_mul,neg_inj] using J

private theorem split_four {p : ℕ} {a : G} (prime : p.Prime) (odd : p%2=1) (N : normZ a=p) :
    ∃ f : G →+* ZMod ((p^2)^2), f a^4=0 ∧ IsUnit (f (star a)) := by
  have E : Odd (normZ a) := N ▸ StageTwo.odd_prime odd
  obtain ⟨P⟩ := component_at_divisor (FullPrime.primitive_gaussian_power prime odd N 2)
    (by simpa only [normZ_pow] using E.pow (n:=2)) (s:=p^2)
      (by rw [normZ_pow,N]; simp)
  have kill := P.kill
  have unit := P.other
  rw [map_pow] at kill
  rw [star_pow,map_pow] at unit
  exact ⟨P.f,(show P.f a^4=0 by rw [show (P.f a)^4=((P.f a)^2)^2 by ring,kill]),isUnit_of_mul_isUnit_left (by simpa only [pow_two] using unit)⟩

private theorem part_unit {R : Type*} [CommRing R] (f : G →+* R) {z : G}
    (a : IsUnit (f z)) (b : IsUnit (f (star z))) (d : Digit) (s : Bool) :
    IsUnit (f (side s ((part z d)^2))) := by
  fin_cases d <;> cases s <;> simp [side,part,star_mul,star_pow,map_pow,map_mul,a,b]

private theorem face_at_digit {R : Type*} [CommRing R] (f : G →+* R) (z : G)
    (d u : Digit) (df : d=0 ∨ d=2) (uf : u=0 ∨ u=2)
    (k : (f (side (decide (u=2)) z))^4=0) (v : IsUnit (f (star (side (decide (u=2)) z)))) :
    f (side (decide (d=u)) ((part z d)^2))=0 ∧
    IsUnit (f (side (!decide (d=u)) ((part z d)^2))) := by
  rcases df with rfl|rfl <;> rcases uf with rfl|rfl <;>
    simp [part,side,star_pow,map_pow,←pow_mul] at * <;> exact ⟨k,v⟩

/-- Split modulo p⁴, killing precisely the side of each full digit that contains
the selected Gaussian prime. The remaining factors may include any number of rows. -/
theorem full_face (A : ι → G) (tag : ι → Fin 4) (sign : Fin 4 → Bool) (i : ι)
    {p : ℕ} (prime : p.Prime) (odd : p%2=1) (N : normZ (A i)=p)
    (cop : ∀ k, k≠i → p.Coprime (normZ (A k)).natAbs) (full : tag i=2 ∨ tag i=3) (hi : Bool) :
    ∃ f : G →+* ZMod ((p^2)^2), ∀ j,
      let s := decide (pattern j (tag i)=pattern (heavy hi) (tag i))
      f (side s (cell A tag sign j))=0 ∧ IsUnit (f (side (!s) (cell A tag sign j))) := by
  classical
  let u := pattern (heavy hi) (tag i)
  let a := side (decide (u=2)) (A i)
  obtain ⟨f,K,V⟩ := split_four prime odd ((side_norm ..).trans N : normZ a=p)
  have extreme (j : Fin 4) : pattern j (tag i)=0 ∨ pattern j (tag i)=2 := by
    rcases full with H|H <;> rw [H] <;> fin_cases j <;> decide
  refine ⟨f,fun j => ?_⟩
  let B (k : ι) := (part (A k) (pattern j (tag k)))^2
  let s := decide (pattern j (tag i)=u)
  obtain ⟨dead,live⟩ := face_at_digit f (A i) _ u (extreme j) (extreme (heavy hi)) K V
  change f (side s (B i))=0 at dead
  change IsUnit (f (side (!s) (B i))) at live
  have prod (c : Bool) : f (side c (∏ k, B k))=∏ k, f (side c (B k)) := by
    cases c <;> simp [side,star_prod,map_prod]
  have zero : f (side s (∏ k, B k))=0 := by
    rw [prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) dead
  have unit : IsUnit (f (side (!s) (∏ k, B k))) := by
    rw [prod,IsUnit.prod_univ_iff]
    intro k
    by_cases E : k=i
    · simpa only [E] using live
    · obtain ⟨L,R⟩ := units_at_coprime_norm f ((cop k E).pow_left 2)
      exact part_unit f L R _ _
  change f (side s (if sign j then ∏ k, B k else -(∏ k, B k)))=0 ∧
    IsUnit (f (side (!s) (if sign j then ∏ k, B k else -(∏ k, B k))))
  cases S : sign j <;> cases T : s <;> simp_all [side,map_neg,star_neg]

#print axioms assignment
#print axioms ofCells
#print axioms full_face
end MagicSquareCenter.MixedFullRow
