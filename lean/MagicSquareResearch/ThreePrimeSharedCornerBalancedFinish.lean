import MagicSquareResearch.ThreePrimeSharedCornerBalancedFinishNormalized
import MagicSquareResearch.ThreePrimeSharedCornerBalancedBridge
import MagicSquareResearch.ThreePrimeDoubleInterior

/-! The shared-corner case with a retained balanced simple-prime index is impossible. -/
namespace ThreePrimeResidual.SharedCornerBalanced.Finish

open MagicSquareCenter
open Physical.Binary.ThreeBlock
open Physical (block)
open ContentCensus (conjugate)
open DoubleInterior (depths)
open SharedCornerBalanced (Fits side norm_side fit_conj orientedBit grid_pair_conditions)

private def atR (r i : ℕ) : ℕ := if r=2 then i else 4-i
private def relative (b : Bool) (k : ℕ) : ℕ := if b then k else 4-k

private theorem orient_at_R {P Q R : G} {a b c : ℕ} (ha : a≤4) (hb : b≤4)
    (hc : c=0 ∨ c=2) {x y : ℤ} {j : Fin 4}
    (fit : Fits (block P 4 a*block Q 4 b*block R 2 c) x y j) :
    Fits (R^2*(block P 4 (atR c a)*block Q 4 (atR c b))) x y j := by
  rcases hc with rfl | rfl
  · have E : star (block P 4 a)=block P 4 (4-a) := by
      simpa [conjugate] using CubedContent.conjugate_block true P ha
    have F : star (block Q 4 b)=block Q 4 (4-b) := by
      simpa [conjugate] using CubedContent.conjugate_block true Q hb
    apply fit_conj fit
    rw [star_mul,star_mul,E,F,show block R 2 0=(star R)^2 by norm_num [block]]
    rw [star_pow,star_star,show atR 0 a=4-a from rfl,show atR 0 b=4-b from rfl]
    ring
  · rw [show block R 2 2=R^2 by norm_num [block]] at fit
    simpa [atR,mul_assoc,mul_comm,mul_left_comm] using fit

private theorem extreme_block (z : G) {r k : ℕ} (h : k=0 ∨ k=4) :
    block z 4 (atR r k)=(side z (orientedBit r k))^4 := by
  rcases h with rfl | rfl <;> by_cases b : r=2 <;> norm_num [atR,orientedBit,side,block,b]

private theorem relative_block (z : G) (b : Bool) {k : ℕ} (h : k≤4) :
    block (side z b) 4 (relative b k)=block z 4 k := by
  cases b <;> simp [side,relative,block,Nat.sub_sub_self h]
  ring

private theorem middle_relative {r k : ℕ} (b : Bool) (h : k=1 ∨ k=3) :
    relative b (atR r k)=1 ∨ relative b (atR r k)=3 := by
  cases b <;> rcases h with rfl | rfl <;> by_cases q : r=2 <;> norm_num [atR,relative,q]

private theorem opposite_side (z : G) {b c : Bool} (h : b≠c) :
    side z c=star (side z b) := by
  cases b <;> cases c <;> simp_all [side]

private theorem remaining :
    ∀ s t : Fin 4, t≠s → ∃ u v : Fin 4, u≠s ∧ v≠s ∧ u≠t ∧ v≠t ∧ u≠v := by decide

private theorem corner_and_edge :
    ∀ s t : Fin 4, s.val<2 → 2 ≤ t.val → ∃ u v : Fin 4,
      u.val<2 ∧ 2 ≤ v.val ∧ u≠s ∧ v≠s ∧ u≠t ∧ v≠t ∧ u≠v := by decide

private theorem shared_word (P Q R : G) (i j : ℕ) :
    (R^2*(P^i*Q^j))*star (P^(4-i)*Q^(4-j)) =
      R^2*(block P 4 i*block Q 4 j) := by
  simp only [block,star_mul,star_pow]
  ring

set_option maxHeartbeats 800000 in
theorem grid_excluded {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i) (rep : Represents a depths I x y)
    {s t : Fin 4} (sc : s.val<2) (ts : t≠s)
    (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3) (bal : I t 2=1) : False := by
  let facts := fun (u v : Fin 4) => grid_pair_conditions H prim distinct sq N bound rep
    (u:=u) (v:=v) sc ts sp sq' bal
  obtain ⟨u,v,us,vs,ut,vt,uv⟩ := remaining s t ts
  obtain ⟨_,_,te,r8,lo,_⟩ := facts u v us vs ut vt uv
  obtain ⟨u,v,uc,ve,us,vs,ut,vt,uv⟩ := corner_and_edge s t sc te
  obtain ⟨dP,dQ,_,_,_,_⟩ := facts u v us vs ut vt uv
  have unique (i : Fin 3) := CubedContent.single_interior H prim sq N rep i
  have ep (l : Fin 4) (ls : l≠s) : I l 0=0 ∨ I l 0=4 := by
    have B : I l 0≤4 := bound l 0
    by_contra! h
    exact ls (unique 0 l s ⟨by omega,show I l 0<4 by omega⟩ ⟨by omega,show I s 0<4 by omega⟩)
  have eq (l : Fin 4) (ls : l≠s) : I l 1=0 ∨ I l 1=4 := by
    have B : I l 1≤4 := bound l 1
    by_contra! h
    exact ls (unique 1 l s ⟨by omega,show I l 1<4 by omega⟩ ⟨by omega,show I s 1<4 by omega⟩)
  have er (l : Fin 4) (lt : l≠t) : I l 2=0 ∨ I l 2=2 := by
    have B : I l 2≤2 := bound l 2
    by_contra! h
    exact lt (unique 2 l t ⟨by omega,show I l 2<2 by omega⟩ ⟨by omega,show I t 2<2 by omega⟩)
  have fit (l : Fin 4) (lt : l≠t) :
      Fits ((a 2)^2*(block (a 0) 4 (atR (I l 2) (I l 0))*
        block (a 1) 4 (atR (I l 2) (I l 1)))) x y l :=
    orient_at_R (bound l 0) (bound l 1) (er l lt) (rep l)
  have balR : block (a 2) 2 (I t 2)=((p 2:ℤ):G) := by
    rw [bal,←N 2,normZ_eq,Zsqrtd.norm_eq_mul_conj]
    norm_num [block]
  have dr : (↑(p 2 ^ 2):ℤ) ∣ directions x y t := by
    have h : (p 2:G)∣fullWord a depths (I t) := by
      change (p 2:G)∣(block (a 0) 4 (I t 0)*block (a 1) 4 (I t 1)*block (a 2) 2 (I t 2))
      rw [balR,Int.cast_natCast]
      exact dvd_mul_left _ _
    have D := FullPrime.rational_square_divides_offset h
    push_cast
    rcases abs_eq_abs.mp (rep t).symm with e | e <;> rw [e]
    · exact D
    · exact dvd_neg.mpr D
  let bp := orientedBit (I u 2) (I u 0)
  let bq := orientedBit (I u 2) (I u 1)
  let P := side (a 0) bp
  let Q := side (a 1) bq
  let i := relative bp (atR (I s 2) (I s 0))
  let j := relative bq (atR (I s 2) (I s 1))
  have NP : normZ P=p 0 := (norm_side ..).trans (N 0)
  have NQ : normZ Q=p 1 := (norm_side ..).trans (N 1)
  have hi : i=1 ∨ i=3 := middle_relative bp sp
  have hj : j=1 ∨ j=3 := middle_relative bq sq'
  have Fs' := fit s (Ne.symm ts)
  have Hs₀ : block P 4 i=block (a 0) 4 (atR (I s 2) (I s 0)) := by
    apply relative_block
    dsimp [atR]
    split <;> first | exact bound s 0 | omega
  have Hs₁ : block Q 4 j=block (a 1) 4 (atR (I s 2) (I s 1)) := by
    apply relative_block
    dsimp [atR]
    split <;> first | exact bound s 1 | omega
  rw [←Hs₀,←Hs₁] at Fs'
  have Fs : Fits (((a 2)^2*(P^i*Q^j))*star (P^(4-i)*Q^(4-j))) x y s := by
    rw [shared_word]
    exact Fs'
  have Fu := fit u ut
  rw [extreme_block (a 0) (ep u us),extreme_block (a 1) (eq u us)] at Fu
  have Fv := fit v vt
  rw [extreme_block (a 0) (ep v vs),extreme_block (a 1) (eq v vs),
      opposite_side (a 0) dP,opposite_side (a 1) dQ,←star_pow,←star_pow,←star_mul'] at Fv
  have K : (P^i*Q^j)*(P^(4-i)*Q^(4-j))=P^4*Q^4 := by
    rw [mul_mul_mul_comm (P^i) (Q^j) (P^(4-i)) (Q^(4-j)),
      ←pow_add,←pow_add,show i+(4-i)=4 by omega,show j+(4-j)=4 by omega]
  have Fo : Fits (((a 2)^2*(P^i*Q^j))*(P^(4-i)*Q^(4-j))) x y u := by
    rw [mul_assoc,K]
    exact Fu
  have Fe : Fits ((a 2)^2*star ((P^i*Q^j)*(P^(4-i)*Q^(4-j)))) x y v := by
    rw [K]
    exact Fv
  have po (l : Fin 3) : p l%2=1 := by
    have := primitive_center_prime_mod_four (H.prime l) (H.dvd_center l) prim sq
    omega
  have ne {i j : Fin 3} (h : i≠j) : p i≠p j := fun h' => h (H.different h')
  exact normalized_excluded (H.prime 0) (H.prime 1) (H.prime 2)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (po 0) (po 1) (po 2) (by have := (H.prime 2).two_le; omega)
    NP NQ (N 2) sc uc te ve us vt dr lo hi hj Fs Fo Fe

/-- On the original board, a shared nonbinary corner at both depth-two
primes cannot coexist with a balanced simple-prime column elsewhere. -/
theorem square_excluded {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s t : Fin 4} (sc : s.val<2) (ts : t≠s)
    (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3) (bal : I t 2=1) : False := by
  have root : e = p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 1 := H.center
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center root
    (H.prime 0) (H.prime 1) (H.prime 2) (by decide)
  let x := g 0 0 - g 1 1
  let y := g 0 2 - g 1 1
  have board : g = grid ((e:ℤ)^2) x y := ((lines_iff g line).mp lines).2.trans
    (congrArg (fun m => grid m x y) center)
  exact grid_excluded H (x:=x) (y:=y) (by rwa [←board]) (by rwa [←board])
    (by rwa [←board]) N bound rep sc ts sp sq' bal

/-- The shared exceptional corner is excluded for every simple-prime
position. An extreme simple-prime index in all retained columns is covered
by the previous double-interior obstruction. -/
theorem shared_corner_excluded {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s : Fin 4} (sc : s.val<2) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3) :
    False := by
  by_cases bal : ∃ t, t≠s ∧ I t 2=1
  · obtain ⟨t,ts,ht⟩ := bal
    exact square_excluded lines distinct sq H center N bound rep sc ts sp sq' ht
  · apply DoubleInterior.square_excluded lines distinct sq H center N bound rep sc sp sq'
    intro t ts
    have cap : I t 2≤2 := bound t 2
    have not_middle : I t 2≠1 := fun ht => bal ⟨t,ts,ht⟩
    omega

#print axioms grid_excluded
#print axioms square_excluded
#print axioms shared_corner_excluded
end ThreePrimeResidual.SharedCornerBalanced.Finish

