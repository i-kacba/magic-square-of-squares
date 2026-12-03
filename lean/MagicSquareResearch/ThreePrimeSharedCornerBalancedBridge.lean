import MagicSquareResearch.ThreePrimeSharedCornerBalancedPatterns

/-! Restrictions on actual five-factor boards with one retained balanced column. -/
namespace ThreePrimeResidual.SharedCornerBalanced
open MagicSquareCenter
open Physical.Binary.ThreeBlock
open Physical (block)
open DoubleInterior (depths)
open MagicSquareCenter.Witness.FourPrimeSharedColumn (shared_offset_dvd)

/-- The side of a depth-two row after orienting an extreme simple-prime
column to contain the unstarred simple-prime factor. -/
def orientedBit (rIndex depthIndex : ℕ) : Bool :=
  if rIndex=2 then decide (depthIndex=4) else !decide (depthIndex=4)

private theorem side_relative (z : G) (a b : Bool) :
    side (side z a) (decide (b=a))=side z b := by
  cases a <;> cases b <;> simp [side]

private theorem endpoint (Z : G) {n : ℕ} (H : n=0 ∨ n=4) :
    block Z 4 n=(side Z (decide (n=4)))^4 := by
  rcases H with rfl | rfl <;> norm_num [block,side]

private theorem orient_extreme {P Q R : G} {a b c : ℕ}
    (ha : a=0 ∨ a=4) (hb : b=0 ∨ b=4) (hc : c=0 ∨ c=2)
    {x y : ℤ} {j : Fin 4} (fit : Fits (block P 4 a*block Q 4 b*block R 2 c) x y j) :
    Fits ((side P (orientedBit c a))^4*(side Q (orientedBit c b))^4*R^2) x y j := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals first
    | simpa [block,side,orientedBit] using fit
    | apply fit_conj fit; norm_num [block,side,orientedBit,star_mul,star_pow]; ring

/-- The two columns other than the shared corner and balanced column
change both depth-two sides after they are oriented at the simple prime. -/
theorem grid_pair_conditions {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i) (rep : Represents a depths I x y)
    {s t u v : Fin 4} (sc : s.val<2) (ts : t≠s) (sp : I s 0=1 ∨ I s 0=3)
    (sq' : I s 1=1 ∨ I s 1=3) (bal : I t 2=1)
    (us : u≠s) (vs : v≠s) (ut : u≠t) (vt : v≠t) (uv : u≠v) :
    orientedBit (I u 2) (I u 0)≠orientedBit (I v 2) (I v 0) ∧
    orientedBit (I u 2) (I u 1)≠orientedBit (I v 2) (I v 1) ∧
    2 ≤ t.val ∧ p 2%8=1 ∧
    2*((p 0:ℤ)*(p 1:ℤ))^4<(p 2:ℤ)^4 ∧ 6*(p 2:ℤ)^2<((p 0:ℤ)*(p 1:ℤ))^8 := by
  have unique (i : Fin 3) := CubedContent.single_interior H prim sq N rep i
  have ext0 (j : Fin 4) (ne : j≠s) : I j 0=0 ∨ I j 0=4 := by
    have B : I j 0≤4 := bound j 0
    by_contra! h
    exact ne (unique 0 j s ⟨by omega,show I j 0<4 by omega⟩
      ⟨by omega,show I s 0<4 by omega⟩)
  have ext1 (j : Fin 4) (ne : j≠s) : I j 1=0 ∨ I j 1=4 := by
    have B : I j 1≤4 := bound j 1
    by_contra! h
    exact ne (unique 1 j s ⟨by omega,show I j 1<4 by omega⟩
      ⟨by omega,show I s 1<4 by omega⟩)
  have ext2 (j : Fin 4) (ne : j≠t) : I j 2=0 ∨ I j 2=2 := by
    have B : I j 2≤2 := bound j 2
    by_contra! h
    exact ne (unique 2 j t ⟨by omega,show I j 2<2 by omega⟩
      ⟨by omega,show I t 2<2 by omega⟩)
  have both : ((p 0:ℤ)*(p 1:ℤ))^2 ∣ directions x y s := by
    have D := shared_offset_dvd (W:=block (a 2) 2 (I s 2)) (N 0) (N 1) sp sq'
    rcases abs_eq_abs.mp (rep s).symm with h | h <;> rw [h]
    · exact D
    · exact dvd_neg.mpr D
  have dp : (↑(p 0 ^ 2):ℤ) ∣ directions x y s := by
    push_cast
    exact (by rw [mul_pow]; exact dvd_mul_right _ _ : (p 0:ℤ)^2 ∣ ((p 0:ℤ)*(p 1:ℤ))^2).trans both
  have dq : (↑(p 1 ^ 2):ℤ) ∣ directions x y s := by
    push_cast
    exact (by rw [mul_pow]; exact dvd_mul_left _ _ : (p 1:ℤ)^2 ∣ ((p 0:ℤ)*(p 1:ℤ))^2).trans both
  have Rb : block (a 2) 2 (I t 2)=((p 2:ℤ):G) := by
    rw [bal,←N 2,normZ_eq,Zsqrtd.norm_eq_mul_conj]
    norm_num [block]
  have dr : (↑(p 2 ^ 2):ℤ) ∣ directions x y t := by
    have h : (p 2:G)∣fullWord a depths (I t) := by
      change (p 2:G)∣(block (a 0) 4 (I t 0)*block (a 1) 4 (I t 1)*block (a 2) 2 (I t 2))
      rw [Rb,Int.cast_natCast]
      exact dvd_mul_left _ _
    have D := FullPrime.rational_square_divides_offset h
    push_cast
    rcases abs_eq_abs.mp (rep t).symm with e | e <;> rw [e]
    · exact D
    · exact dvd_neg.mpr D
  let P := side (a 0) (orientedBit (I u 2) (I u 0))
  let Q := side (a 1) (orientedBit (I u 2) (I u 1))
  let b := decide (orientedBit (I v 2) (I v 0)=orientedBit (I u 2) (I u 0))
  let c := decide (orientedBit (I v 2) (I v 1)=orientedBit (I u 2) (I u 1))
  let tb := decide (decide (I t 0=4)=orientedBit (I u 2) (I u 0))
  let tc := decide (decide (I t 1=4)=orientedBit (I u 2) (I u 1))
  have NP : normZ P=p 0 := (norm_side ..).trans (N 0)
  have NQ : normZ Q=p 1 := (norm_side ..).trans (N 1)
  have Fu : Fits ((P^4*Q^4)*(a 2)^2) x y u :=
    orient_extreme (ext0 u us) (ext1 u us) (ext2 u ut) (rep u)
  have Fv : Fits (((side P b)^4*(side Q c)^4)*(a 2)^2) x y v := by
    dsimp only [P,Q,b,c]
    rw [side_relative,side_relative]
    exact orient_extreme (ext0 v vs) (ext1 v vs) (ext2 v vt) (rep v)
  have Ft : Fits (((side P tb)^4*(side Q tc)^4)*((p 2:ℤ):G)) x y t := by
    dsimp only [P,Q,tb,tc]
    rw [side_relative,side_relative,←Rb,←endpoint (a 0) (ext0 t ts),←endpoint (a 1) (ext1 t ts)]
    exact rep t
  have pf (i : Fin 3) : p i%4=1 :=
    primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
  have po (i : Fin 3) : p i%2=1 := by have := pf i; omega
  have pNe {i j : Fin 3} (ne : i≠j) : p i≠p j := fun h => ne (H.different h)
  cases hb : b <;> cases hc : c
  · have V := two_flips (H.prime 0) (H.prime 1) (H.prime 2)
      (pNe (by decide)) (pNe (by decide)) (pNe (by decide)) (po 0) (po 1) (pf 2)
      NP NQ (N 2) sc us vs ut vt uv dp dq dr Fu (by simpa [hb,hc,side] using Fv)
    have dvdR : (p 2:ℤ)∣directions x y t :=
      (dvd_pow_self _ (by decide : 2≠0)).trans (by exact_mod_cast dr)
    have edge : (p 2:ℤ)∣x+y ∨ (p 2:ℤ)∣x-y := by
      have h := V.1
      fin_cases t
      · norm_num at h
      · norm_num at h
      · exact Or.inl (by simpa [directions] using dvdR)
      · exact Or.inr (by simpa [directions] using dvdR)
    have R8 := primitive_center_edge_prime_mod_eight (H.prime 2) (H.dvd_center 2) prim sq edge
    refine ⟨?_,?_,V.1,R8,V.2⟩
    · intro E
      simp [b,E.symm] at hb
    · intro E
      simp [c,E.symm] at hc
  · exact (one_flip (H.prime 0) (H.prime 1) (H.prime 2)
      (pNe (by decide)) (pNe (by decide)) (pNe (by decide)) (po 0) (pf 2)
      NP NQ (N 2) sc ts us vs ut vt uv dp dr Fu (by simpa [hb,hc,side] using Fv) Ft).elim
  · have U : Fits ((Q^4*P^4)*(a 2)^2) x y u := by simpa only [mul_comm (Q^4) (P^4)] using Fu
    have V : Fits (((star Q)^4*P^4)*(a 2)^2) x y v := by
      rw [mul_comm ((star Q)^4) (P^4)]
      simpa [hb,hc,side] using Fv
    have T : Fits (((side Q tc)^4*(side P tb)^4)*((p 2:ℤ):G)) x y t := by
      simpa only [mul_comm ((side Q tc)^4) ((side P tb)^4)] using Ft
    exact (one_flip (H.prime 1) (H.prime 0) (H.prime 2)
      (pNe (by decide)) (pNe (by decide)) (pNe (by decide)) (po 1) (pf 2)
      NQ NP (N 2) sc ts us vs ut vt uv dq dr U V T).elim
  · have D := (MagicNumbers.magnitudes_of_fits distinct (w:=fun j => fullWord a depths (I j))
      ⟨Or.inl ⟨rep 0,rep 1⟩,Or.inl ⟨rep 2,rep 3⟩⟩).2
    have E : |directions x y u|=|directions x y v| :=
      Fu.symm.trans (by simpa [hb,hc,side] using Fv)
    exact (uv (D ((rep u).trans (E.trans (rep v).symm)))).elim

private theorem remaining_columns :
    ∀ s t : Fin 4, t≠s → ∃ u v : Fin 4, u≠s ∧ v≠s ∧ u≠t ∧ v≠t ∧ u≠v := by decide

/-- The opposite corner is excluded on the original board. For a surviving
edge, the two other columns differ at both depth-two rows. -/
theorem square_conditions {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s t : Fin 4} (sc : s.val<2) (ts : t≠s)
    (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3) (bal : I t 2=1) :
    2 ≤ t.val ∧ p 2%8=1 ∧
    2*((p 0:ℤ)*(p 1:ℤ))^4<(p 2:ℤ)^4 ∧ 6*(p 2:ℤ)^2<((p 0:ℤ)*(p 1:ℤ))^8 ∧
    ∀ u v : Fin 4, u≠s → v≠s → u≠t → v≠t → u≠v →
      orientedBit (I u 2) (I u 0)≠orientedBit (I v 2) (I v 0) ∧
      orientedBit (I u 2) (I u 1)≠orientedBit (I v 2) (I v 1) := by
  have root : e = p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 1 := H.center
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center root
    (H.prime 0) (H.prime 1) (H.prime 2) (by decide)
  let x := g 0 0 - g 1 1
  let y := g 0 2 - g 1 1
  have board : g = grid ((e:ℤ)^2) x y := ((lines_iff g line).mp lines).2.trans
    (congrArg (fun m => grid m x y) center)
  let K := fun (u v : Fin 4) => grid_pair_conditions H (x:=x) (y:=y) (u:=u) (v:=v)
    (by rwa [←board]) (by rwa [←board]) (by rwa [←board]) N bound rep sc ts sp sq' bal
  obtain ⟨u,v,us,vs,ut,vt,uv⟩ := remaining_columns s t ts
  obtain ⟨_,_,T,R,l,h⟩ := K u v us vs ut vt uv
  exact ⟨T,R,l,h,fun u v us vs ut vt uv =>
    ⟨(K u v us vs ut vt uv).1,(K u v us vs ut vt uv).2.1⟩⟩

#print axioms grid_pair_conditions
#print axioms square_conditions
end ThreePrimeResidual.SharedCornerBalanced

