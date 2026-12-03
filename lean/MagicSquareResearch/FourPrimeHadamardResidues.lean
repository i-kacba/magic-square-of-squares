import MagicSquareResearch.FourPrimeHadamardPhysical
import Mathlib.FieldTheory.Finite.Basic

/-! A center prime sees one split component of each column. The product
of the four signed components is an eighth power in class four. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit.Hadamard

open MagicSquareCenter
noncomputable section

private def products {F : Type*} [CommRing F] (u v : Fin 4 → F) : Fin 4 → F :=
  ![u 0*u 1*u 2*u 3, u 0*u 1*v 2*v 3, u 0*v 1*u 2*v 3, u 0*v 1*v 2*u 3]

private def splitProjections {F : Type*} [CommRing F] (u v : Fin 4 → F) : Fin 4 → F :=
  fun j => products u v j^4-products v u j^4

private theorem product_zero {F : Type*} [CommRing F] {u v : Fin 4 → F}
    (i j : Fin 4) (z : u i=0 ∨ v i=0) :
    products u v j=0 ∨ products v u j=0 := by
  fin_cases i
  all_goals
    first
    | change u (0:Fin 4)=0 ∨ v (0:Fin 4)=0 at z
    | change u (1:Fin 4)=0 ∨ v (1:Fin 4)=0 at z
    | change u (2:Fin 4)=0 ∨ v (2:Fin 4)=0 at z
    | change u (3:Fin 4)=0 ∨ v (3:Fin 4)=0 at z
  all_goals fin_cases j <;> rcases z with z|z <;> simp [products,z]

private theorem product_eighth {F : Type*} [CommRing F] {u v : Fin 4 → F}
    (i : Fin 4) (z : u i=0 ∨ v i=0) :
    ∃ k : F, (∏ j, splitProjections u v j)=k^8 := by
  refine ⟨∏ j, if j=i then (u j+v j)^2 else u j*v j,?_⟩
  fin_cases i
  all_goals
    first
    | change u (0:Fin 4)=0 ∨ v (0:Fin 4)=0 at z
    | change u (1:Fin 4)=0 ∨ v (1:Fin 4)=0 at z
    | change u (2:Fin 4)=0 ∨ v (2:Fin 4)=0 at z
    | change u (3:Fin 4)=0 ∨ v (3:Fin 4)=0 at z
  all_goals rcases z with z|z <;>
    simp [Fin.prod_univ_four,splitProjections,products,z] <;> ring

private theorem split_powers {p m : ℕ} [Fact p.Prime] (hp : p=16*m+1)
    {u v : Fin 4 → ZMod p} (i : Fin 4) (z : u i=0 ∨ v i=0)
    (nz : ∀ j, splitProjections u v j≠0) :
    (∀ j, (splitProjections u v j)^(4*m)=1) ∧
      (∏ j, splitProjections u v j)^(2*m)=1 := by
  have K : 4*(4*m)=p-1 := by omega
  have L : 8*(2*m)=p-1 := by omega
  have even : Even (4*m) := ⟨2*m,by omega⟩
  constructor
  · intro j
    rcases product_zero i j z with h|h
    · have E : splitProjections u v j= -(products v u j^4) := by simp [splitProjections,h]
      have N : products v u j≠0 := by intro V; exact nz j (by simp [E,V])
      rw [E,even.neg_pow,←pow_mul,K,ZMod.pow_card_sub_one_eq_one N]
    · have E : splitProjections u v j=products u v j^4 := by simp [splitProjections,h]
      have N : products u v j≠0 := by intro V; exact nz j (by simp [E,V])
      rw [E,←pow_mul,K,ZMod.pow_card_sub_one_eq_one N]
  · obtain ⟨k,E⟩ := product_eighth i z
    have kn : k≠0 := by
      intro hk
      exact (Finset.prod_ne_zero_iff.mpr (fun j (_ : j∈Finset.univ) => nz j))
        (E.trans (by rw [hk,zero_pow (by decide : 8≠0)]))
    rw [E,←pow_mul,L,ZMod.pow_card_sub_one_eq_one kn]

private def split {F : Type*} [CommRing F] (I : F) (hI : I^2= -1) : G →+* F where
  toFun z := (z.re:F)+I*(z.im:F)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [Zsqrtd.re_add,Zsqrtd.im_add,Int.cast_add]; ring
  map_mul' x y := by
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one]
    linear_combination -(x.im:F)*(y.im:F)*hI

private theorem split_norm {F : Type*} [CommRing F] (I : F) (hI : I^2= -1) (a : G) :
    split I hI a*split I hI (star a)=(normZ a:F) := by
  simp only [split,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    Zsqrtd.re_star,Zsqrtd.im_star,normZ,Int.cast_neg,Int.cast_add,Int.cast_pow]
  linear_combination -((a.im:F)^2)*hI

private theorem split_im {F : Type*} [CommRing F] (I : F) (hI : I^2= -1) (a : G) :
    split I hI a-split I hI (star a)=2*I*(a.im:F) := by
  simp only [split,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg]
  ring

private theorem projections_split {F : Type*} [CommRing F] (I : F) (hI : I^2= -1)
    (a : Fin 4 → G) (j : Fin 4) :
    splitProjections (fun k => split I hI (a k)) (fun k => split I hI (star (a k))) j =
      2*I*(pairedProjections a j:F) := by
  let w : Fin 4 → G := ![cornerPair a*edgePair a,cornerPair a*star (edgePair a),
    cornerConjugatePair a*edgeConjugatePair a,cornerConjugatePair a*star (edgeConjugatePair a)]
  have E : pairedProjections a j=(w j).im := by fin_cases j <;> rfl
  rw [E,←split_im I hI]
  fin_cases j <;>
    simp [splitProjections,products,w,cornerPair,cornerConjugatePair,edgePair,
      edgeConjugatePair,star_mul,star_pow,map_mul,map_pow] <;> ring

private theorem abs_cast_pow {p k : ℕ} (even : Even k) {x y : ℤ} (h : |x|=|y|) :
    (x:ZMod p)^k=(y:ZMod p)^k := by
  rcases abs_eq_abs.mp h with E|E
  · rw [E]
  · rw [E,Int.cast_neg,even.neg_pow]

private theorem ratio_powers {p m : ℕ} [Fact p.Prime] {x y : ZMod p} (xn : x≠0)
    (hx : x^(4*m)=1) (hy : y^(4*m)=1) (ha : (x+y)^(4*m)=1) (hs : (x-y)^(4*m)=1)
    (prod : (x*y*(x+y)*(x-y))^(2*m)=1) :
    ∃ t : ZMod p, t^(4*m)=1 ∧ (1+t)^(4*m)=1 ∧ (1-t)^(4*m)=1 ∧
      (t*(1-t^2))^(2*m)=1 := by
  have plus : 1+y/x=(x+y)/x := by field_simp [xn]
  have minus : 1-y/x=(x-y)/x := by field_simp [xn]
  have mul : (y/x)*(1-(y/x)^2)=(x*y*(x+y)*(x-y))/x^4 := by
    field_simp [xn]
    ring
  have X : (x^4)^(2*m)=1 := by
    rw [←pow_mul,show 4*(2*m)=(4*m)*2 by omega,pow_mul,hx,one_pow]
  refine ⟨y/x,?_,?_,?_,?_⟩
  · rw [div_pow,hy,hx,div_one]
  · rw [plus,div_pow,ha,hx,div_one]
  · rw [minus,div_pow,hs,hx,div_one]
  · rw [mul,div_pow,prod,X,div_one]

/-- At every center prime congruent to 1 modulo 16, the usual three
fourth-power ratios have an eighth-power product in the Hadamard layout. -/
theorem center_ratio {p m : ℕ} [Fact p.Prime] (hp : p=16*m+1)
    (I : ZMod p) (hI : I^2= -1)
    {a : Fin 4 → G} {X Y : ℤ} (i : Fin 4) (hN : (normZ (a i):ZMod p)=0)
    (nonzero : ∀ j, (pairedProjections a j:ZMod p)≠0)
    (layout : ∀ j, |pairedProjections a j|=|directions X Y j|) :
    ∃ t : ZMod p, t^(4*m)=1 ∧ (1+t)^(4*m)=1 ∧ (1-t)^(4*m)=1 ∧
      (t*(1-t^2))^(2*m)=1 := by
  let u k := split I hI (a k)
  let v k := split I hI (star (a k))
  let C := (2:ZMod p)*I
  have In : I≠0 := by intro Z; simp [Z] at hI
  have twoN : (2:ZMod p)≠0 := by
    have min := (Fact.out : p.Prime).two_le
    have two : p>2 := by omega
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) two)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h))
  have Cn : C≠0 := mul_ne_zero twoN In
  have Z : u i*v i=0 := (split_norm I hI (a i)).trans hN
  have eq (j) : splitProjections u v j=C*(pairedProjections a j:ZMod p) :=
    projections_split I hI a j
  have nz j : splitProjections u v j≠0 := by rw [eq]; exact mul_ne_zero Cn (nonzero j)
  obtain ⟨V,W⟩ := split_powers hp i (mul_eq_zero.mp Z) nz
  have transport (k : ℕ) (even : Even k) (j : Fin 4) :
      (splitProjections u v j)^k=(C*(directions X Y j:ZMod p))^k := by
    rw [eq]
    simp only [mul_pow,abs_cast_pow even (layout j)]
  have four (j) : (C*(directions X Y j:ZMod p))^(4*m)=1 :=
    (transport (4*m) ⟨2*m,by omega⟩ j).symm.trans (V j)
  have eight : (∏ j, C*(directions X Y j:ZMod p))^(2*m)=1 := by
    rw [←Finset.prod_pow]
    simp_rw [←transport (2*m) ⟨m,by omega⟩]
    rwa [Finset.prod_pow]
  let x := C*(X:ZMod p)
  let y := C*(Y:ZMod p)
  have xn : x≠0 := by
    have E := transport (4*m) ⟨2*m,by omega⟩ 0
    have N : 4*m≠0 := by
      have prime : p.Prime := Fact.out
      have O := prime.two_le
      omega
    intro q
    change (splitProjections u v 0)^(4*m)=x^(4*m) at E
    rw [V 0,q,zero_pow N] at E
    exact one_ne_zero E
  have F (j : Fin 4) : C*(directions X Y j:ZMod p)=
      (![x,y,x+y,x-y] : Fin 4 → ZMod p) j := by
    fin_cases j <;> simp [directions,x,y,mul_add,mul_sub]
  have powAt (j : Fin 4) : ((![x,y,x+y,x-y] : Fin 4 → ZMod p) j)^(4*m)=1 := by
    rw [←F]
    exact four j
  refine ratio_powers xn (powAt 0) (powAt 1) (powAt 2) (powAt 3) ?_
  rw [Fin.prod_univ_four,F 0,F 1,F 2,F 3] at eight
  exact eight

def obstructsRatio (p m : ℕ) : Prop :=
  ¬ ∃ t : ZMod p, t^(4*m)=1 ∧ (1+t)^(4*m)=1 ∧ (1-t)^(4*m)=1 ∧
    (t*(1-t^2))^(2*m)=1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem obstructs_401 : obstructsRatio 401 25 := by
  unfold obstructsRatio
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem obstructs_433 : obstructsRatio 433 27 := by
  unfold obstructsRatio
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem obstructs_641 : obstructsRatio 641 40 := by
  unfold obstructsRatio
  decide +kernel

/-- This local exclusion does not choose generators for any of the four
prime norms. Only the membership of a prime in the center is specified. -/
theorem excluded_center_class {e primes a M x y} (H : Support e primes) (A : Factors primes a)
    (S : Aligned a M x y) (pure : ∀ j i, M j i≠1)
    {p m : ℕ} [Fact p.Prime] (hp : p=16*m+1)
    (I : ZMod p) (hI : I^2= -1) (obs : obstructsRatio p m)
    (ip : ∃ j, primes j=p) : ¬Switched (signs M) 4 := by
  intro sw
  obtain ⟨k,hk⟩ := ip
  obtain ⟨ρ,b,X,Y,B,_,proj,cop,_⟩ := physical_hadamard H A S pure sw
  have N : (normZ (b (ρ k)):ZMod p)=0 := by
    have E := B.norm (ρ k)
    simp only [Function.comp_apply,Equiv.symm_apply_apply,hk] at E
    rw [E,Int.cast_natCast,ZMod.natCast_self]
  have D : p∣e := hk ▸ H.dvd k
  have nz (j : Fin 4) : (pairedProjections b j:ZMod p)≠0 := by
    intro Z
    have V := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp Z
    have P : p∣(pairedProjections b j).natAbs :=
      by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr V
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Fact.out,P,D⟩) (cop j)
  exact obs (center_ratio hp I hI (ρ k) N nz proj)

/-- Class four is excluded whenever the center contains any one of these
three primes, irrespective of the other generators and the center height. -/
theorem excluded_401_433_641 {e p a M x y} (H : Support e p) (A : Factors p a)
    (S : Aligned a M x y) (pure : ∀ j i, M j i≠1)
    (bad : ∃ i, p i=401 ∨ p i=433 ∨ p i=641) : ¬Switched (signs M) 4 := by
  obtain ⟨i,hi|hi|hi⟩ := bad
  · let : Fact (Nat.Prime 401) := ⟨by norm_num⟩
    exact excluded_center_class H A S pure (p:=401) (m:=25) (by decide) 20
      (by decide +kernel) obstructs_401 ⟨i,hi⟩
  · let : Fact (Nat.Prime 433) := ⟨by norm_num⟩
    exact excluded_center_class H A S pure (p:=433) (m:=27) (by decide) 254
      (by decide +kernel) obstructs_433 ⟨i,hi⟩
  · let : Fact (Nat.Prime 641) := ⟨by norm_num⟩
    exact excluded_center_class H A S pure (p:=641) (m:=40) (by decide) 487
      (by decide +kernel) obstructs_641 ⟨i,hi⟩

/-- Original-board entry point with the all-unit hypothesis on its four
actual displacements. The five-class catalogue still applies. -/
theorem square_excluded_hadamard {g : Fin 3 → Fin 3 → ℤ} {v : ℤ}
    (lines : Lines g v) (prim : Primitive g) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) {e : ℕ} {p : Fin 4 → ℕ}
    (center : g 1 1=(e:ℤ)^2) (H : Support e p)
    (units : ∀ j, (directions (g 0 0-g 1 1) (g 0 2-g 1 1) j).natAbs.Coprime e)
    (bad : ∃ i, p i=401 ∨ p i=433 ∨ p i=641) :
    ∃ a M, Factors p a ∧ Aligned a M (g 0 0-g 1 1) (g 0 2-g 1 1) ∧
      (∀ j i, M j i≠1) ∧ (∃! n, Switched (signs M) n) ∧
      ¬Switched (signs M) 4 := by
  obtain ⟨a,M,A,S,pure,unique,_⟩ := square_catalogue lines prim distinct sq center H units
  exact ⟨a,M,A,S,pure,unique,excluded_401_433_641 H A S pure bad⟩

#print axioms center_ratio
#print axioms excluded_401_433_641
#print axioms square_excluded_hadamard

end
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit.Hadamard

