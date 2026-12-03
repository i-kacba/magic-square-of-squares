import MagicSquareResearch.ThreePrimeSharedEdgeJointGap

/-! The shared edge with three interior indices on the original board. -/
namespace ThreePrimeResidual.SharedEdge.JointInterior
open MagicSquareCenter
open Physical (retained block)
open Physical.Binary.ThreeBlock
open DoubleInterior (depths)
open SharedCornerBalanced (side orientedBit Fits)
open ThreePrimeResidual.SharedEdge.Balanced (Sign sign_mul)

def PairsChecked (p q r : ℕ) (Q : G) (f : G →+* ZMod (r^2))
    (e : Fin 3 → ℤ) (b c : Fin 3 → Bool) : Prop :=
  ∀ i j, Pair b c i j → ∃ g : G →+* ZMod (p^2),
    Equation g Q e i j ∧ Equation f Q e i j ∧
    (↑((p*r)^2):ℤ) ∣ normZ (comparisonWord Q e i j) ∧
    (if i=2 ∨ j=2 then 6*((p:ℤ)*(r:ℤ))^2<(q:ℤ)^8 else p*r≤q^2)

def OppositeCorners (B : Fin 3 → G) (X : G) : Prop :=
  (B 0=X^2 ∧ B 1=(star X)^2) ∨ (B 1=X^2 ∧ B 0=(star X)^2)

/-- The finite list is the injective triples of sides and the three signs.
For each entry the norm equality determines at most one simple prime.
The second equation and the simultaneous projections are additional tests
on the same entry. -/
def FiniteReduction (p q r : ℕ) (P Q X : G) : Prop :=
  ∃ (b c : Fin 3 → Bool) (e : Fin 3 → ℤ),
    Function.Injective (fun i => (b i,c i)) ∧ (∀ i, Sign (e i)) ∧
    let B := reducedBlocks P Q b c
    let L := retainedSum e B
    let M := sharedDifference e B
    primitiveFactor L≠0 ∧
      normZ L=(primitiveFactor L:ℤ)^2*(r:ℤ)^4 ∧
      ((M*star L).im)^2=((p:ℤ)*(q:ℤ))^4*normZ L*X.im^2 ∧
      (OppositeCorners B X → e 0≠e 1) ∧
      SkewPrime r ∧
      ∃ f : G →+* ZMod (r^2), PairsChecked p q r Q f e b c ∧ PairsChecked q p r P f e c b

private theorem pair_ne {b c : Fin 3 → Bool} {i j : Fin 3} (H : Pair b c i j) : i≠j := by
  intro h
  subst j
  exact (by decide : true≠false) (H.2.1.symm.trans H.2.2)

private theorem paired :
    ∀ (b c : Fin 3 → Bool), Function.Injective (fun i => (b i,c i)) →
      ∃ i j k l, Pair b c i j ∧ Pair c b k l ∧
        ((i=2 ∨ j=2) ∨ (k=2 ∨ l=2)) := by decide +kernel

private theorem checked {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (p5 : 5≤p) (r5 : 5≤r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {Q : G} (NQ : normZ Q=q) {f : G →+* ZMod (r^2)} {b c : Fin 3 → Bool} {e : Fin 3 → ℤ}
    (S : ∀ i, Sign (e i))
    (H : ∀ i j, Pair b c i j → ∃ g : G →+* ZMod (p^2),
      Equation g Q e i j ∧ Equation f Q e i j ∧
      (↑((p*r)^2):ℤ)∣normZ (comparisonWord Q e i j)) :
    PairsChecked p q r Q f e b c := by
  intro i j U
  obtain ⟨g,G,F,D⟩ := H i j U
  refine ⟨g,G,F,D,?_⟩
  by_cases w : i=2 ∨ j=2
  · rw [if_pos w]
    exact skew_product_bound hp hq hr p5 r5 po qo ro NQ (pair_ne U) w (sign_mul (S i) (S j)) D
  · rw [if_neg w]
    exact pure_product_bound hp hq hr pr po qo ro NQ (fun h => w (Or.inl h))
      (fun h => w (Or.inr h)) (sign_mul (S i) (S j)) G F

private theorem shared_square {p : ℕ} {P : G} (N : normZ P=p)
    {i : ℕ} (h : i=1 ∨ i=3) :
    (block P 4 i)^2=(((p:ℤ):G)^2)*(side P (decide (i=3)))^4 := by
  have E : ((p:ℤ):G)=P*star P := by rw [←N,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  rw [E]
  rcases h with rfl|rfl <;> norm_num [block,side,star_pow] <;> ring

private theorem blocks_odd {P Q : G} (op : Odd (normZ P)) (oq : Odd (normZ Q))
    (b c : Fin 3 → Bool) (i : Fin 3) : Odd (reducedBlocks P Q b c i).re := by
  have t (Z : G) (o : Odd (normZ Z)) (a : Bool) :
      Odd ((side Z a)^8).re ∧ Even ((side Z a)^8).im := by
    rw [show 8=4*2 by decide,pow_mul]
    apply Dyadic.square_parity
    rw [normZ_pow,SharedCornerBalanced.norm_side]
    exact o.pow
  have HP := t P op (b i)
  have HQ := t Q oq (c i)
  unfold reducedBlocks
  rw [Zsqrtd.re_mul]
  simpa only [neg_one_mul,neg_mul,sub_eq_add_neg,one_mul] using
    (HP.1.mul HQ.1).sub_even (HQ.2.mul_left ((side P (b i))^8).im)

set_option maxHeartbeats 1500000 in
theorem grid_reduction {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i) (rep : Represents a depths I x y)
    {s : Fin 4} (sc : 2 ≤ s.val) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3)
    (sr : I s 2=1) :
    FiniteReduction (p 0) (p 1) (p 2) (a 0) (a 1)
      ((side (a 0) (decide (I s 0=3)))^4*(side (a 1) (decide (I s 1=3)))^4) := by
  have unique (i : Fin 3) := CubedContent.single_interior H prim sq N rep i
  have ep (l : Fin 4) (ls : l≠s) : I l 0=0 ∨ I l 0=4 := by
    have B : I l 0≤4 := bound l 0
    by_contra! h
    exact ls (unique 0 l s ⟨by omega,show I l 0<4 by omega⟩ ⟨by omega,show I s 0<4 by omega⟩)
  have eq (l : Fin 4) (ls : l≠s) : I l 1=0 ∨ I l 1=4 := by
    have B : I l 1≤4 := bound l 1
    by_contra! h
    exact ls (unique 1 l s ⟨by omega,show I l 1<4 by omega⟩ ⟨by omega,show I s 1<4 by omega⟩)
  have er (l : Fin 4) (ls : l≠s) : I l 2=0 ∨ I l 2=2 := by
    have B : I l 2≤2 := bound l 2
    by_contra! h
    exact ls (unique 2 l s ⟨by omega,show I l 2<2 by omega⟩ ⟨by omega,show I s 2<2 by omega⟩)
  have away : ∀ s : Fin 4, ∀ i : Fin 3, retained s i≠s := by decide +kernel
  let b := fun i : Fin 3 => orientedBit (I (retained s i) 2) (I (retained s i) 0)
  let c := fun i : Fin 3 => orientedBit (I (retained s i) 2) (I (retained s i) 1)
  let W := word (a 0) (a 1) (a 2) b c
  let B := reducedBlocks (a 0) (a 1) b c
  have fit (i : Fin 3) : Fits (W i) x y (retained s i) := by
    let j := retained s i
    have T := Balanced.orient_at_R (bound j 0) (bound j 1) (er j (away s i)) (rep j)
    rw [Balanced.extreme_block (a 0) (ep j (away s i)),
      Balanced.extreme_block (a 1) (eq j (away s i))] at T
    change Fits ((a 2)^2*((side (a 0) (b i))^4*(side (a 1) (c i))^4)) x y j at T
    change Fits (((side (a 0) (b i))^4*(side (a 1) (c i))^4)*(a 2)^2) x y j
    rwa [mul_comm]
  have mag := (MagicNumbers.magnitudes_of_fits distinct (w:=fun j => fullWord a depths (I j))
      ⟨Or.inl ⟨rep 0,rep 1⟩,Or.inl ⟨rep 2,rep 3⟩⟩)
  have inj : Function.Injective (fun i => (b i,c i)) := by
    intro i j hh
    have rr : ∀ s : Fin 4, Function.Injective (retained s) := by decide +kernel
    apply rr s
    apply mag.2
    change |offset (fullWord a depths (I (retained s i)))|=
      |offset (fullWord a depths (I (retained s j)))|
    rw [rep (retained s i),rep (retained s j),←fit i,←fit j]
    change |offset (word (a 0) (a 1) (a 2) b c i)|=|offset (word (a 0) (a 1) (a 2) b c j)|
    rw [word,word,show b i=b j from congrArg Prod.fst hh,show c i=c j from congrArg Prod.snd hh]
  let X := (side (a 0) (decide (I s 0=3)))^4*(side (a 1) (decide (I s 1=3)))^4
  let m := ((p 0:ℤ)*(p 1:ℤ))^2
  have RB : block (a 2) 2 (I s 2)=((p 2:ℤ):G) := by
    rw [sr,←N 2,normZ_eq,Zsqrtd.norm_eq_mul_conj]
    norm_num [block]
  have shared : |directions x y s|=|m*(p 2:ℤ)^2*X.im| := by
    have E : (fullWord a depths (I s))^2=((m*(p 2:ℤ)^2:ℤ):G)*X := by
      change ((block (a 0) 4 (I s 0)*block (a 1) 4 (I s 1))*block (a 2) 2 (I s 2))^2=_
      rw [mul_pow,mul_pow,shared_square (N 0) sp,shared_square (N 1) sq',RB]
      dsimp only [m,X]
      push_cast
      ring
    have scale (k : ℤ) (Z : G) : ((k:G)*Z).im=k*Z.im := by simp [Zsqrtd.im_mul]
    simpa only [offset,E,scale] using (rep s).symm
  have d0 : directions x y s≠0 := by
    intro hz
    have E := rep s
    rw [hz,abs_zero,abs_eq_zero] at E
    exact mag.1 s E
  have X0 : X.im≠0 := by
    intro h
    rw [h,mul_zero,abs_zero,abs_eq_zero] at shared
    exact d0 shared
  have divs {n : ℤ} (D : n∣m*(p 2:ℤ)^2) : n∣directions x y s := by
    rcases abs_eq_abs.mp shared with h|h
    · rw [h]
      exact dvd_mul_of_dvd_left D _
    · rw [h]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left D _)
  have dp : (↑(p 0 ^ 2):ℤ)∣directions x y s := by
    apply divs
    dsimp only [m]
    rw [mul_pow,Nat.cast_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dq : (↑(p 1 ^ 2):ℤ)∣directions x y s := by
    apply divs
    dsimp only [m]
    rw [mul_pow,Nat.cast_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dr : (↑(p 2 ^ 2):ℤ)∣directions x y s := by
    apply divs
    rw [Nat.cast_pow]
    exact dvd_mul_left _ _
  have p4 (i : Fin 3) : p i%4=1 :=
    primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
  have po (i : Fin 3) : p i%2=1 := by have := p4 i; omega
  have p5 (i : Fin 3) : 5≤p i := by have := p4 i; have := (H.prime i).two_le; omega
  have ne {i j : Fin 3} (h : i≠j) : p i≠p j := fun z => h (H.different z)
  have oddP (i : Fin 3) : Odd (p i:ℤ) := by exact_mod_cast Nat.odd_iff.mpr (po i)
  obtain ⟨eps,S,ret,sha,proj⟩ := signed_board sc (W:=fun i => offset (W i)) fit
  have E (i : Fin 3) : offset (W i)=(B i*(a 2)^4).im := word_offset ..
  simp only [E] at ret sha
  obtain ⟨k0,rN,cross⟩ := exact_reduction (H.prime 2) (po 2) (N 2)
    (blocks_odd (by rw [N 0]; exact oddP 0) (by rw [N 1]; exact oddP 1) b c)
    S ret sha shared
  have avoid : OppositeCorners B X → eps 0≠eps 1 := by
    intro O sig
    have O' : Odd (m*(p 2:ℤ)^2) := ((oddP 0).mul (oddP 1)).pow.mul (oddP 2).pow
    rcases O with ⟨h,k⟩|⟨h,k⟩
    · rw [h,k,sig] at sha
      exact conjugate_difference_excluded O' X0 sha shared
    · rw [h,k,←sig] at sha
      exact conjugate_difference_excluded (X:=star X) O'
        (by rw [Zsqrtd.im_star]; exact neg_ne_zero.mpr X0)
        (by simpa only [star_star] using sha)
        (by simpa only [Zsqrtd.im_star,mul_neg,abs_neg] using shared)
  have pr : p 0≠p 2 := ne (by decide)
  have qr : p 1≠p 2 := ne (by decide)
  obtain ⟨f,V,U⟩ := simultaneous (H.prime 0) (H.prime 1) (H.prime 2) pr qr
    (po 0) (po 1) (po 2) (N 0) (N 1) (N 2) S (proj _ dp) (proj _ dq) (proj _ dr)
  have Rskew : SkewPrime (p 2) := by
    obtain ⟨i,j,k,l,K,L,J⟩ := paired b c inj
    rcases J with a'|b'
    · obtain ⟨_,_,E,_⟩ := V i j K
      exact skew_prime (H.prime 2) (H.prime 1) qr.symm (p4 2) (N 1) f
        (skew_comparison (pair_ne K) a' (sign_mul (S i) (S j)) E)
    · obtain ⟨_,_,E,_⟩ := U k l L
      exact skew_prime (H.prime 2) (H.prime 0) pr.symm (p4 2) (N 0) f
        (skew_comparison (pair_ne L) b' (sign_mul (S k) (S l)) E)
  refine ⟨b,c,eps,inj,S,k0,rN,?_,avoid,Rskew,f,?_,?_⟩
  · change ((sharedDifference eps B*star (retainedSum eps B)).im)^2 =
      ((p 0:ℤ)*(p 1:ℤ))^4*normZ (retainedSum eps B)*X.im^2
    simpa only [m,←pow_mul,Nat.reduceMul] using cross
  · exact checked (H.prime 0) (H.prime 1) (H.prime 2) pr (p5 0) (p5 2)
      (po 0) (po 1) (po 2) (N 1) S V
  · exact checked (H.prime 1) (H.prime 0) (H.prime 2) qr (p5 1) (p5 2)
      (po 1) (po 0) (po 2) (N 0) S U

theorem square_reduction {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s : Fin 4} (sc : 2 ≤ s.val) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3)
    (sr : I s 2=1) :
    FiniteReduction (p 0) (p 1) (p 2) (a 0) (a 1)
      ((side (a 0) (decide (I s 0=3)))^4*(side (a 1) (decide (I s 1=3)))^4) := by
  have root : e = p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 1 := H.center
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center root
    (H.prime 0) (H.prime 1) (H.prime 2) (by decide)
  let x := g 0 0 - g 1 1
  let y := g 0 2 - g 1 1
  have board : g = grid ((e:ℤ)^2) x y := ((lines_iff g line).mp lines).2.trans
    (congrArg (fun m => grid m x y) center)
  exact grid_reduction H (x:=x) (y:=y) (by rwa [←board]) (by rwa [←board]) (by rwa [←board])
    N bound rep sc sp sq' sr

#print axioms grid_reduction
#print axioms square_reduction
end ThreePrimeResidual.SharedEdge.JointInterior

