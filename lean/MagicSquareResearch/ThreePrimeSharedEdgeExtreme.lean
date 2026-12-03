import MagicSquareResearch.ThreePrimeSharedEdgeBalanced
import MagicSquareResearch.ThreePrimeSharedEdgeRecovery

/-! Necessary conditions on the remaining layouts at the shared edge. -/
namespace ThreePrimeResidual.SharedEdge
open MagicSquareCenter
open Physical.Binary.ThreeBlock
open Physical (block retained)
open DoubleInterior (depths)
open SharedCornerBalanced (side orientedBit)

private theorem side_power (z : G) (b : Bool) (n : ℕ) :
    side (z^n) b=(side z b)^n := by
  cases b <;> simp [side,star_pow]

private theorem exceptional_square {p : ℕ} {P : G} (N : normZ P=p)
    {i : ℕ} (h : i=1 ∨ i=3) :
    (block P 4 i)^2=(((p:ℤ):G)^2)*side (P^4) (decide (i=3)) := by
  have E : ((p:ℤ):G)=P*star P := by rw [←N,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  rw [E]
  rcases h with rfl|rfl <;> norm_num [block,side,star_pow] <;> ring

private theorem simple_square {r : ℕ} {R : G} (N : normZ R=r) {i : ℕ} (h : i≤2)
    (o : Odd (r:ℤ)) :
    Odd ((block R 2 i)^2).re ∧
      ∀ m : ℤ, m∣(R^4).im → m∣((block R 2 i)^2).im := by
  have nr : Odd (normZ R) := by rw [N]; exact o
  have O := (Dyadic.fourth_parity nr).1
  have classes : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases classes with rfl|rfl|rfl
  · have E : (block R 2 0)^2=star (R^4) := by
      norm_num [block,star_pow,←pow_mul]
    rw [E,Zsqrtd.re_star,Zsqrtd.im_star]
    exact ⟨O,fun _ => dvd_neg.mpr⟩
  · have E : block R 2 1=((r:ℤ):G) := by
      rw [←N,normZ_eq,Zsqrtd.norm_eq_mul_conj]
      norm_num [block]
    rw [E,←Int.cast_pow,Zsqrtd.re_intCast,Zsqrtd.im_intCast]
    exact ⟨o.pow,fun _ _ => dvd_zero _⟩
  · have E : (block R 2 2)^2=R^4 := by norm_num [block,←pow_mul]
    exact ⟨by simpa only [E] using O,by simp [E]⟩

private theorem scaled_re (z : G) (L : ℤ) : (((L:G)*z).re)=L*z.re := by
  simp [Zsqrtd.re_mul]

private theorem scaled_im (z : G) (L : ℤ) : (((L:G)*z).im)=L*z.im := by
  simp [Zsqrtd.im_mul]

set_option maxHeartbeats 1200000 in
/-- At every dyadic level the two fourth-power imaginary coordinates have
the same divisibility. Each common level also forces one further factor
of two in the fourth power of the simple-prime generator. -/
theorem grid_extreme_conditions {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i) (rep : Represents a depths I x y)
    {s : Fin 4} (sc : 2 ≤ s.val) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3)
    (rExt : ∀ j, j≠s → I j 2=0 ∨ I j 2=2) :
    (p 2:ℤ)^4≤9*((p 0:ℤ)*(p 1:ℤ))^8 ∧
    ∀ k : ℕ, ((2:ℤ)^k∣((a 0)^4).im ↔ (2:ℤ)^k∣((a 1)^4).im) ∧
      ((2:ℤ)^k∣((a 0)^4).im → (2:ℤ)^(k+1)∣((a 2)^4).im) := by
  have unique (i : Fin 3) := CubedContent.single_interior H prim sq N rep i
  have ep (l : Fin 4) (ls : l≠s) : I l 0=0 ∨ I l 0=4 := by
    have B : I l 0≤4 := bound l 0
    by_contra! h
    exact ls (unique 0 l s ⟨by omega,show I l 0<4 by omega⟩ ⟨by omega,show I s 0<4 by omega⟩)
  have eq (l : Fin 4) (ls : l≠s) : I l 1=0 ∨ I l 1=4 := by
    have B : I l 1≤4 := bound l 1
    by_contra! h
    exact ls (unique 1 l s ⟨by omega,show I l 1<4 by omega⟩ ⟨by omega,show I s 1<4 by omega⟩)
  have away : ∀ s : Fin 4, ∀ i : Fin 3, retained s i≠s := by decide +kernel
  let b := fun i : Fin 3 => orientedBit (I (retained s i) 2) (I (retained s i) 0)
  let c := fun i : Fin 3 => orientedBit (I (retained s i) 2) (I (retained s i) 1)
  have fit (i : Fin 3) :
      |(((side ((a 0)^4) (b i))^2*(side ((a 1)^4) (c i))^2)*(a 2)^4).im|=
        |directions x y (retained s i)| := by
    let j := retained s i
    have E := Balanced.orient_at_R (bound j 0) (bound j 1) (rExt j (away s i)) (rep j)
    rw [Balanced.extreme_block (a 0) (ep j (away s i)), Balanced.extreme_block (a 1) (eq j (away s i))] at E
    rw [side_power,side_power]
    change |(((a 2)^2*((side (a 0) (b i))^4*(side (a 1) (c i))^4))^2).im|=
      |directions x y (retained s i)| at E
    simpa only [mul_pow,←pow_mul,Nat.reduceMul,mul_comm ((a 2)^4)] using E
  have pOdd (i : Fin 3) : Odd (p i:ℤ) := by
    have B := primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
    exact_mod_cast Nat.odd_iff.mpr (by omega : p i%2=1)
  have P := Dyadic.fourth_parity (z:=a 0) (by rw [N 0]; exact pOdd 0)
  have Q := Dyadic.fourth_parity (z:=a 1) (by rw [N 1]; exact pOdd 1)
  let Z := (block (a 2) 2 (I s 2))^2
  obtain ⟨Zodd,Zim⟩ := simple_square (N 2) (bound s 2) (pOdd 2)
  let L : ℤ := ((p 0:ℤ)*(p 1:ℤ))^2
  let S := (L:G)*Z
  have Sre : Odd S.re := by
    change Odd (((L:G)*Z).re)
    rw [scaled_re]
    exact ((pOdd 0).mul (pOdd 1)).pow.mul Zodd
  have Sdiv (m : ℤ) (h : m∣((a 2)^4).im) : m∣S.im := by
    change m∣(((L:G)*Z).im)
    rw [scaled_im]
    exact dvd_mul_of_dvd_right (Zim m h) L
  have shared :
      |((side ((a 0)^4) (decide (I s 0=3))*side ((a 1)^4) (decide (I s 1=3)))*S).im|=
        |directions x y s| := by
    have E : (fullWord a depths (I s))^2=
        (side ((a 0)^4) (decide (I s 0=3))*side ((a 1)^4) (decide (I s 1=3)))*S := by
      change ((block (a 0) 4 (I s 0)*block (a 1) 4 (I s 1))*block (a 2) 2 (I s 2))^2=_
      rw [mul_pow,mul_pow,exceptional_square (N 0) sp,exceptional_square (N 1) sq']
      dsimp only [S,L,Z]
      push_cast
      ring
    exact (congrArg (fun z : G => |z.im|) E).symm.trans (rep s)
  have step (k : ℕ) (A : (2:ℤ)^k∣((a 0)^4).im) (B : (2:ℤ)^k∣((a 1)^4).im) :=
    Dyadic.matched_divisibility sc P.1 Q.1 P.2 Q.2 A B Sre (Sdiv _) fit shared
  have same (k : ℕ) : (2:ℤ)^k∣((a 0)^4).im ↔ (2:ℤ)^k∣((a 1)^4).im := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases d : (2:ℤ)^k∣((a 0)^4).im
      · exact (step k d (ih.mp d)).2
      · have d' : ¬(2:ℤ)^k∣((a 1)^4).im := mt ih.mpr d
        have L : (2:ℤ)^k∣(2:ℤ)^(k+1) := by rw [pow_succ]; exact dvd_mul_right _ _
        exact iff_of_false (fun h => d (L.trans h)) (fun h => d' (L.trans h))
  refine ⟨?_,fun k => ⟨same k,fun h => (step k h ((same k).mp h)).1⟩⟩
  let B := fun i : Fin 3 => (side ((a 0)^4) (b i))^2*(side ((a 1)^4) (c i))^2
  have Bnorm (i : Fin 3) : normZ (B i)=((p 0:ℤ)*(p 1:ℤ))^8 := by
    simp only [B,normZ_mul,normZ_pow,SharedCornerBalanced.norm_side,N,←pow_mul,Nat.reduceMul,mul_pow]
  have Bodd (i : Fin 3) : Odd (B i).re := by
    let U := side ((a 0)^4) (b i)
    let V := side ((a 1)^4) (c i)
    have Uo : Odd (normZ U) := by
      rw [show U=side ((a 0)^4) (b i) from rfl,SharedCornerBalanced.norm_side,normZ_pow,N]
      exact (pOdd 0).pow
    have Vo : Odd (normZ V) := by
      rw [show V=side ((a 1)^4) (c i) from rfl,SharedCornerBalanced.norm_side,normZ_pow,N]
      exact (pOdd 1).pow
    change Odd (U^2*V^2).re
    rw [Zsqrtd.re_mul]
    simpa only [neg_one_mul,neg_mul,sub_eq_add_neg,one_mul] using
      (((Dyadic.square_parity Uo).1.mul (Dyadic.square_parity Vo).1).sub_even
        ((Dyadic.square_parity Vo).2.mul_left (U^2).im))
  have ro : p 2%2=1 := Nat.odd_iff.mp (by exact_mod_cast pOdd 2)
  obtain ⟨_,_,_,_,_,cap⟩ := retained_recovery (H.prime 2) ro (N 2) sc Bnorm Bodd fit
  exact cap

theorem square_remaining {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s : Fin 4} (sc : 2 ≤ s.val) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3) :
    (∀ t, t≠s → I t 2=0 ∨ I t 2=2) ∧
    Joint (p 0) (p 1) (a 0) (a 1) ∧ PrimeConditions (p 0) (p 1) ∧
    (p 2:ℤ)^4≤9*((p 0:ℤ)*(p 1:ℤ))^8 ∧
    ∀ k : ℕ, ((2:ℤ)^k∣((a 0)^4).im ↔ (2:ℤ)^k∣((a 1)^4).im) ∧
      ((2:ℤ)^k∣((a 0)^4).im → (2:ℤ)^(k+1)∣((a 2)^4).im) := by
  have ext := Balanced.square_extreme_retained lines distinct sq H center N bound rep sc sp sq'
  have data := square_conditions lines distinct sq H center N bound rep sc sp sq' ext
  refine ⟨ext,data.1,data.2,?_⟩
  have root : e = p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 1 := H.center
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center root
    (H.prime 0) (H.prime 1) (H.prime 2) (by decide)
  let x := g 0 0 - g 1 1
  let y := g 0 2 - g 1 1
  have board : g = grid ((e:ℤ)^2) x y := ((lines_iff g line).mp lines).2.trans
    (congrArg (fun m => grid m x y) center)
  exact grid_extreme_conditions H (x:=x) (y:=y) (by rwa [←board]) (by rwa [←board])
    N bound rep sc sp sq' ext

#print axioms grid_extreme_conditions
#print axioms square_remaining
end ThreePrimeResidual.SharedEdge

