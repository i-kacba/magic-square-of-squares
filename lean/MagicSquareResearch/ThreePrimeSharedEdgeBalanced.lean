import MagicSquareResearch.ThreePrimeSharedEdgeBalancedPatterns

/-! The shared exceptional edge on the original integer board. -/
namespace ThreePrimeResidual.SharedEdge.Balanced
open MagicSquareCenter
open Physical.Binary.ThreeBlock
open Physical (block)
open ContentCensus (conjugate)
open DoubleInterior (depths)
open SharedCornerBalanced (Fits side norm_side fit_conj orientedBit)
open MagicSquareCenter.Witness.FourPrimeSharedColumn (shared_offset_dvd)

def atR (r i : ℕ) : ℕ := if r=2 then i else 4-i
private def relative (b : Bool) (k : ℕ) : ℕ := if b then k else 4-k

theorem orient_at_R {P Q R : G} {a b c : ℕ} (ha : a≤4) (hb : b≤4)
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

theorem extreme_block (z : G) {r k : ℕ} (h : k=0 ∨ k=4) :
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


private theorem side_relative (z : G) (a b : Bool) :
    side (side z a) (decide (b=a))=side z b := by
  cases a <;> cases b <;> simp [side]

private theorem endpoint (Z : G) {n : ℕ} (H : n=0 ∨ n=4) :
    block Z 4 n=(side Z (decide (n=4)))^4 := by
  rcases H with rfl | rfl <;> norm_num [block,side]

private theorem positions :
    ∀ s t : Fin 4, 2 ≤ s.val → t≠s → ∃ u v : Fin 4, u.val<2 ∧
      u≠s ∧ v≠s ∧ u≠t ∧ v≠t ∧ u≠v := by decide +kernel

private theorem physical_weights :
    ∀ s t u v : Fin 4, 2 ≤ s.val → u.val<2 → t≠s → u≠s → v≠s → u≠t → v≠t → u≠v →
      weight t u=1 ∧ weight t v=1 ∧ weight s u=1 ∧
      (weight t s=if t.val<2 then 1 else 2) ∧ (weight s v=if t.val<2 then 2 else 1) ∧
      ((weight s t=1 ∧ weight s u=1) ∨ (weight s t=1 ∧ weight s u=2) ∨
        (weight s t=2 ∧ weight s u=1)) ∧
      ((weight s t=1 ∧ weight s v=1) ∨ (weight s t=1 ∧ weight s v=2) ∨
        (weight s t=2 ∧ weight s v=1)) := by decide +kernel

private theorem shared_word (P Q R : G) (i j : ℕ) :
    R^2*((P^i*Q^j)*star (P^(4-i)*Q^(4-j))) =
      R^2*(block P 4 i*block Q 4 j) := by
  simp only [block,star_mul,star_pow]
  ring

set_option maxHeartbeats 1400000 in
theorem grid_excluded {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i) (rep : Represents a depths I x y)
    {s t : Fin 4} (sc : 2 ≤ s.val) (ts : t≠s)
    (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3) (bal : I t 2=1) : False := by
  obtain ⟨u,v,uc,us,vs,ut,vt,uv⟩ := positions s t sc ts
  obtain ⟨ru,rv,wu,ws,wv,wu',wv'⟩ := physical_weights s t u v sc uc ts us vs ut vt uv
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

  have both : ((p 0:ℤ)*(p 1:ℤ))^2 ∣ directions x y s := by
    have D := shared_offset_dvd (W:=block (a 2) 2 (I s 2)) (N 0) (N 1) sp sq'
    rcases abs_eq_abs.mp (rep s).symm with h|h <;> rw [h]
    · exact D
    · exact dvd_neg.mpr D
  have dp : (↑(p 0 ^ 2):ℤ) ∣ directions x y s := by
    push_cast
    exact (by rw [mul_pow]; exact dvd_mul_right _ _ : (p 0:ℤ)^2 ∣ ((p 0:ℤ)*(p 1:ℤ))^2).trans both
  have dq : (↑(p 1 ^ 2):ℤ) ∣ directions x y s := by
    push_cast
    exact (by rw [mul_pow]; exact dvd_mul_left _ _ : (p 1:ℤ)^2 ∣ ((p 0:ℤ)*(p 1:ℤ))^2).trans both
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
  have Fs : Fits ((a 2)^2*((P^i*Q^j)*star (P^(4-i)*Q^(4-j)))) x y s := by
    rw [shared_word]
    exact Fs'

  have Fu := fit u ut
  rw [extreme_block (a 0) (ep u us),extreme_block (a 1) (eq u us)] at Fu
  let b := decide (orientedBit (I v 2) (I v 0)=bp)
  let c := decide (orientedBit (I v 2) (I v 1)=bq)
  let tb := decide (decide (I t 0=4)=bp)
  let tc := decide (decide (I t 1=4)=bq)
  have Fv : Fits ((a 2)^2*((side P b)^4*(side Q c)^4)) x y v := by
    have F := fit v vt
    rw [extreme_block (a 0) (ep v vs),extreme_block (a 1) (eq v vs)] at F
    dsimp only [P,Q,b,c]
    rw [side_relative,side_relative]
    exact F
  have Ft : Fits (((side P tb)^4*(side Q tc)^4)*((p 2:ℤ):G)) x y t := by
    dsimp only [P,Q,tb,tc]
    rw [side_relative,side_relative,←balR,←endpoint (a 0) (ep t ts),←endpoint (a 1) (eq t ts)]
    exact rep t
  have p4 (l : Fin 3) : p l%4=1 :=
    primitive_center_prime_mod_four (H.prime l) (H.dvd_center l) prim sq
  have po (l : Fin 3) : p l%2=1 := by have := p4 l; omega
  have p5 (l : Fin 3) : 5≤p l := by have := p4 l; have := (H.prime l).two_le; omega
  have ne {i j : Fin 3} (h : i≠j) : p i≠p j := fun h' => h (H.different h')
  cases hb : b <;> cases hc : c
  · have F : Fits ((a 2)^2*star (P^4*Q^4)) x y v := by
      simpa [star_mul',star_pow,hb,hc,side] using Fv
    exact two_changes (H.prime 0) (H.prime 1) (H.prime 2) (ne (by decide)) (ne (by decide))
      (ne (by decide)) (po 0) (po 1) (po 2) (p5 0) (p5 1) NP NQ (N 2) hi hj
      ts us vs ut vt ru rv wu ws wv dp dq dr Fs Fu F
  · exact one_change (H.prime 0) (H.prime 1) (H.prime 2) (ne (by decide)) (ne (by decide))
      (ne (by decide)) (po 0) (p5 0) (po 2) NP NQ (N 2) ts us vs ut vt ru rv wu' wv' dp dr
      Fs Fu (by simpa [hb,hc,side] using Fv) Ft
  · have U : Fits ((a 2)^2*(Q^4*P^4)) x y u := by rwa [mul_comm (Q^4)]
    have V : Fits ((a 2)^2*((star Q)^4*P^4)) x y v := by
      rw [mul_comm ((star Q)^4)]
      simpa [hb,hc,side] using Fv
    have F : Fits (((side Q tc)^4*(side P tb)^4)*((p 2:ℤ):G)) x y t := by
      rwa [mul_comm ((side Q tc)^4)]
    exact one_change (H.prime 1) (H.prime 0) (H.prime 2) (ne (by decide)) (ne (by decide))
      (ne (by decide)) (po 1) (p5 1) (po 2) NQ NP (N 2) ts us vs ut vt ru rv wu' wv' dq dr Fs U V F
  · have mag := (MagicNumbers.magnitudes_of_fits distinct (w:=fun j => fullWord a depths (I j))
      ⟨Or.inl ⟨rep 0,rep 1⟩,Or.inl ⟨rep 2,rep 3⟩⟩).2
    have W : Fits ((a 2)^2*(P^4*Q^4)) x y v := by
      simpa [hb,hc,side] using Fv
    have F : |directions x y u|=|directions x y v| := Fu.symm.trans W
    exact uv (mag ((rep u).trans (F.trans (rep v).symm)))

theorem square_excluded {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s t : Fin 4} (sc : 2 ≤ s.val) (ts : t≠s)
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


theorem square_extreme_retained {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s : Fin 4} (sc : 2 ≤ s.val) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3) :
    ∀ t, t≠s → I t 2=0 ∨ I t 2=2 := by
  intro t ts
  have cap : I t 2≤2 := bound t 2
  have ne : I t 2≠1 := fun bal => square_excluded lines distinct sq H center N bound rep sc ts sp sq' bal
  omega

#print axioms grid_excluded
#print axioms square_excluded
#print axioms square_extreme_retained
end ThreePrimeResidual.SharedEdge.Balanced

