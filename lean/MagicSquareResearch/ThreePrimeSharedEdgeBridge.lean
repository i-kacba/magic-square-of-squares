import MagicSquareResearch.ThreePrimeSharedEdgeCore
import MagicSquareResearch.ThreePrimeDoubleInterior

/-! Signed coefficients at a shared physical edge and their split reduction. -/
namespace ThreePrimeResidual.SharedEdge
open MagicSquareCenter Physical
open EFEExceptional
open Physical.Binary.ThreeBlock
open DoubleInterior (depths)
open MagicSquareCenter.Witness.FourPrimeSharedColumn (shared_offset_dvd)

private def side (z : G) (s : Bool) : G := if s then z else star z

private theorem abs_star (z : G) : |offset (star z)| = |offset z| := by
  simp [offset, ← star_pow, Zsqrtd.im_star]

private theorem conjugate_magnitude (a b r : G) :
    |offset (a^4*b^4*r^2)| = |offset ((star a)^4*(star b)^4*(star r)^2)| := by
  rw [← abs_star (a^4*b^4*r^2)]
  congr 2
  simp only [star_mul, star_pow]
  ring

private theorem oriented {P Q R : G} {i j k : ℕ}
    (hi : i=0 ∨ i=4) (hj : j=0 ∨ j=4) (hk : k=0 ∨ k=2) :
    ∃ t u : Bool,
      |offset (side P t ^ 4 * side Q u ^ 4 * R^2)| =
      |offset (block P 4 i * block Q 4 j * block R 2 k)| := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact ⟨true, true, by simpa [block, side] using conjugate_magnitude P Q R⟩
  · exact ⟨false, false, by norm_num [block, side]⟩
  · exact ⟨true, false, by simpa [block, side] using conjugate_magnitude P (star Q) R⟩
  · exact ⟨false, true, by norm_num [block, side]⟩
  · exact ⟨false, true, by simpa [block, side] using conjugate_magnitude (star P) Q R⟩
  · exact ⟨true, false, by norm_num [block, side]⟩
  · exact ⟨false, false, by simpa [block, side] using conjugate_magnitude (star P) (star Q) R⟩
  · exact ⟨true, true, by norm_num [block, side]⟩

/-- The retained order is corner, corner, and the other edge. -/
def coefficient (i : Fin 3) : ℤ := if i=2 then 2 else 1

private def correction (s : Fin 4) (i : Fin 3) : ℤ :=
  if s=2 ∧ i=1 then -1 else 1

private theorem residue_directions {A : Type*} [CommRing A] {s : Fin 4} (edge : 2 ≤ s.val)
    {x y : ℤ} (vanish : (directions x y s : A)=0) (i : Fin 3) :
    (directions x y (retained s i) : A) = (correction s i:A)*(coefficient i:A)*(x:A) := by
  fin_cases s
  · norm_num at edge
  · norm_num at edge
  · have Z : (x:A)+(y:A)=0 := by simpa [directions] using vanish
    have Y : (y:A)=-(x:A) := by linear_combination Z
    fin_cases i <;> simp [directions,retained,correction,coefficient,Y] <;> ring
  · have Z : (x:A)-(y:A)=0 := by simpa [directions] using vanish
    have Y : (y:A)=(x:A) := by linear_combination -Z
    fin_cases i <;> simp [directions,retained,correction,coefficient,Y] <;> ring

/-- The same integer signs work at every modulus that kills the removed
physical offset. For the sum edge the middle coefficient changes sign. -/
theorem signed_coefficients {s : Fin 4} (edge : 2 ≤ s.val) {x y : ℤ} {W : Fin 3 → G}
    (fit : ∀ i, |offset (W i)|=|directions x y (retained s i)|) :
    ∃ eps : Fin 3 → ℤ, (∀ i, eps i=1 ∨ eps i= -1) ∧
      ∀ (m : ℕ), ((m:ℤ) ∣ directions x y s) → ∀ i,
        (offset (W i):ZMod m)=(eps i:ZMod m)*(coefficient i:ZMod m)*(x:ZMod m) := by
  have E (i : Fin 3) : ∃ t : ℤ, (t=1 ∨ t= -1) ∧
      offset (W i) = t * directions x y (retained s i) := by
    rcases abs_eq_abs.mp (fit i) with h | h
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h⟩
  choose t signs relation using E
  let eps := fun i => t i * correction s i
  have S (i) : eps i=1 ∨ eps i= -1 := by
    have C : correction s i=1 ∨ correction s i= -1 := by unfold correction; split <;> simp
    dsimp only [eps]
    rcases signs i with h | h <;> rcases C with k | k <;> norm_num [h,k]
  refine ⟨eps,S,fun m D i => ?_⟩
  have z : (directions x y s:ZMod m)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D
  rw [relation i, Int.cast_mul, residue_directions edge z i]
  push_cast [eps]
  ring

private theorem compare_component {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) {P Q R : G} (NP : normZ P=p) (NR : normZ R=r) {c d e : ℤ}
    (eq : (d:ZMod (p^2))*(offset ((star P)^4*Q^4*R^2):ZMod (p^2)) =
      (e:ZMod (p^2))*(c:ZMod (p^2))*(offset ((star P)^4*(star Q)^4*R^2):ZMod (p^2))) :
    ∃ C : Component p P, (d:ZMod (p^2))*C.f (Q^8) =
      (e:ZMod (p^2))*(c:ZMod (p^2))*C.f (star (Q^8)) := by
  obtain ⟨C⟩ := component hp po NP
  refine ⟨C,?_⟩
  let f := C.f
  have kill : f P^8=0 := by
    change C.f P^8=0
    rw [show 8=2*4 by decide,pow_mul,C.kill,zero_pow (by decide)]
  let K := f (star P)^8*f R^4
  have UK : IsUnit K := (C.other.pow 8).mul ((norm_units hp hr pr NR f).1.pow 4)
  have D (V : G) : diff f ((star P)^4*V^4*R^2) = f V^8*K := by
    simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,
      Nat.reduceMul,kill,K]
    ring
  have E : (d:ZMod (p^2))*diff f ((star P)^4*Q^4*R^2) =
      (e:ZMod (p^2))*(c:ZMod (p^2))*diff f ((star P)^4*(star Q)^4*R^2) := by
    simp only [diff_eq]
    linear_combination f (⟨0,2⟩ : G) * eq
  rw [D Q,D (star Q)] at E
  change (d:ZMod (p^2))*f (Q^8)=_ 
  rw [star_pow,map_pow,map_pow]
  apply UK.mul_left_inj.mp
  linear_combination E

abbrev Pair (u v : Fin 3 → Bool) (i j : Fin 3) := u i=u j ∧ v i=true ∧ v j=false

private theorem paired :
    ∀ (u v : Fin 3 → Bool), Function.Injective (fun i => (u i,v i)) →
      ∃ i j k l, Pair u v i j ∧ Pair v u k l ∧
        ((i=2 ∨ j=2) ∨ (k=2 ∨ l=2)) := by decide +kernel

/-- The exact weighted equation precedes any specialization of the two
coefficients. The only canceled factor is an established unit. -/
theorem same_side_equation {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) {P Q R : G} (NP : normZ P=p) (NR : normZ R=r)
    {u v : Fin 3 → Bool} {i j : Fin 3} (pair : Pair u v i j)
    {eps : Fin 3 → ℤ} (sign : ∀ i, eps i=1 ∨ eps i= -1) {x : ℤ}
    (signed : ∀ i, (offset (side P (u i)^4*side Q (v i)^4*R^2):ZMod (p^2))=
      (eps i:ZMod (p^2))*(coefficient i:ZMod (p^2))*(x:ZMod (p^2))) :
    ∃ f : G →+* ZMod (p^2), (coefficient j:ZMod (p^2))*f (Q^8) =
      ((eps i*eps j:ℤ):ZMod (p^2))*(coefficient i:ZMod (p^2))*f (star (Q^8)) := by
  let W := fun k => side P (u k)^4*side Q (v k)^4*R^2
  have E : (coefficient j:ZMod (p^2))*(offset (W i):ZMod (p^2)) =
      ((eps i*eps j:ℤ):ZMod (p^2))*(coefficient i:ZMod (p^2))*(offset (W j):ZMod (p^2)) := by
    dsimp [W]
    rw [signed i,signed j]
    rcases sign j with h | h <;> rw [h] <;> push_cast <;> ring
  obtain ⟨h,hh,hh'⟩ := pair
  dsimp [W] at E
  rw [←h,hh,hh'] at E
  let T := star (side P (u i))
  have NT : normZ T=p := by
    dsimp [T]
    cases u i <;> simp [side,normZ_star,NP]
  obtain ⟨C,K⟩ := compare_component hp hr pr po (Q:=Q) NT NR
    (c:=coefficient i) (d:=coefficient j) (e:=eps i*eps j) (by simpa [T,side] using E)
  exact ⟨C.f,K⟩

private theorem classify {p : ℕ} {f : G →+* ZMod (p^2)} {Q : G} {i j : Fin 3}
    (ne : i≠j) {d : ℤ} (hd : d=1 ∨ d= -1)
    (eq : (coefficient j:ZMod (p^2))*f (Q^8) =
      (d:ZMod (p^2))*(coefficient i:ZMod (p^2))*f (star (Q^8))) :
    Compare f Q (decide (i=2 ∨ j=2)) := by
  by_cases hi : i=2
  · have hj : j≠2 := fun h => ne (hi.trans h.symm)
    simp [Compare,hi]
    left
    rcases hd with H | H
    · exact Or.inl (by simpa [coefficient,hi,hj,H] using eq)
    · exact Or.inr (by simpa [coefficient,hi,hj,H] using eq)
  · by_cases hj : j=2
    · simp [Compare,hj]
      right
      rcases hd with H | H
      · exact Or.inl (by simpa [coefficient,hi,hj,H] using eq.symm)
      · have E : 2*f (Q^8) = -(f (star (Q^8))) := by simpa [coefficient,hi,hj,H] using eq
        exact Or.inr (by linear_combination E)
    · simp [Compare,hi,hj]
      rcases hd with H | H
      · exact Or.inl (by simpa [coefficient,hi,hj,H] using eq)
      · exact Or.inr (by simpa [coefficient,hi,hj,H] using eq)

def Joint (p q : ℕ) (P Q : G) : Prop :=
  ∃ (bp bq : Bool) (f : G →+* ZMod (p^2)) (g : G →+* ZMod (q^2)),
    (bp=true ∨ bq=true) ∧ Compare f Q bp ∧ Compare g P bq

theorem retained_comparisons {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1)
    {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {s : Fin 4} (edge : 2 ≤ s.val) {x y : ℤ}
    (pd : (↑(p^2):ℤ) ∣ directions x y s) (qd : (↑(q^2):ℤ) ∣ directions x y s)
    (inj : Function.Injective (fun j => |directions x y j|))
    {u v : Fin 3 → Bool}
    (fit : ∀ i, |offset (side P (u i)^4*side Q (v i)^4*R^2)|=
      |directions x y (retained s i)|) : Joint p q P Q := by
  have I : Function.Injective (fun i => (u i,v i)) := by
    intro i j eq
    have rr : ∀ s : Fin 4, Function.Injective (retained s) := by decide
    apply rr s
    apply inj
    change |directions x y (retained s i)|=|directions x y (retained s j)|
    change (u i,v i)=(u j,v j) at eq
    have hu : u i=u j := congrArg Prod.fst eq
    have hv : v i=v j := congrArg Prod.snd eq
    rw [←fit i,←fit j,hu,hv]
  obtain ⟨i,j,k,l,U,V,S⟩ := paired u v I
  obtain ⟨eps,sign,E⟩ := signed_coefficients edge fit
  have E' (i : Fin 3) : (offset (side Q (v i)^4*side P (u i)^4*R^2):ZMod (q^2))=
      (eps i:ZMod (q^2))*(coefficient i:ZMod (q^2))*(x:ZMod (q^2)) := by
    rw [mul_comm (side Q (v i)^4)]
    exact E (q^2) qd i
  obtain ⟨f,F⟩ := same_side_equation hp hr pr po NP NR U sign (E (p^2) pd)
  obtain ⟨g,G'⟩ := same_side_equation hq hr qr qo NQ NR V sign E'
  have sep {a b : Fin 3} {u v} (h : Pair u v a b) : a≠b := by
    intro eq
    subst b
    exact (by decide : true ≠ false) (h.2.1.symm.trans h.2.2)
  have sig (a b : Fin 3) : eps a*eps b=1 ∨ eps a*eps b= -1 := by
    rcases sign a with A | A <;> rcases sign b with B | B <;> norm_num [A,B]
  exact ⟨_,_,f,g,by simpa using S,classify (sep U) (sig i j) F,classify (sep V) (sig k l) G'⟩

/-- Both primes are one modulo eight. At least one of them also has the
stronger power-residue and height restrictions. -/
def PrimeConditions (p q : ℕ) : Prop :=
  p%8=1 ∧ q%8=1 ∧
    ((SkewPrime p ∧ 6*(p:ℤ)^2<(q:ℤ)^8) ∨ (SkewPrime q ∧ 6*(q:ℤ)^2<(p:ℤ)^8))

theorem joint_prime_conditions {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (p4 : p%4=1) (q4 : q%4=1) {P Q : G} (NP : normZ P=p) (NQ : normZ Q=q)
    (J : Joint p q P Q) : PrimeConditions p q := by
  obtain ⟨bp,bq,f,g,W,A,B⟩ := J
  have po : p%2=1 := by omega
  have qo : q%2=1 := by omega
  cases bp <;> cases bq
  · simp at W
  · have U : PM (f (Q^8)) (f (star (Q^8))) := by simpa [Compare] using A
    have V : Skew g P := by simpa [Compare] using B
    have x := mixed_pure_prime hp hq pq p4 q4 NP NQ f g U V
    have y := skew_prime hq hp pq.symm q4 NP g V
    exact ⟨x.1,y.1,Or.inr ⟨y,skew_height hq hp q4 po NP g V⟩⟩
  · have U : Skew f Q := by simpa [Compare] using A
    have V : PM (g (P^8)) (g (star (P^8))) := by simpa [Compare] using B
    have x := skew_prime hp hq pq p4 NQ f U
    have y := mixed_pure_prime hq hp pq.symm q4 p4 NQ NP g f V U
    exact ⟨x.1,y.1,Or.inl ⟨x,skew_height hp hq p4 qo NQ f U⟩⟩
  · have U : Skew f Q := by simpa [Compare] using A
    have V : Skew g P := by simpa [Compare] using B
    have x := skew_prime hp hq pq p4 NQ f U
    have y := skew_prime hq hp pq.symm q4 NP g V
    exact ⟨x.1,y.1,Or.inl ⟨x,skew_height hp hq p4 qo NQ f U⟩⟩

theorem grid_conditions {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i) (rep : Represents a depths I x y)
    {s : Fin 4} (edge : 2 ≤ s.val) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3)
    (rExt : ∀ j, j≠s → I j 2=0 ∨ I j 2=2) :
    Joint (p 0) (p 1) (a 0) (a 1) ∧ PrimeConditions (p 0) (p 1) := by
  have unique (i : Fin 3) := CubedContent.single_interior H prim sq N rep i
  have ext0 (j : Fin 4) (ne : j≠s) : I j 0=0 ∨ I j 0=4 := by
    have b : I j 0≤4 := bound j 0
    by_contra! h
    exact ne (unique 0 j s ⟨by omega,show I j 0<4 by omega⟩
      ⟨by omega,show I s 0<4 by omega⟩)
  have ext1 (j : Fin 4) (ne : j≠s) : I j 1=0 ∨ I j 1=4 := by
    have b : I j 1≤4 := bound j 1
    by_contra! h
    exact ne (unique 1 j s ⟨by omega,show I j 1<4 by omega⟩
      ⟨by omega,show I s 1<4 by omega⟩)
  have away : ∀ (s : Fin 4) (i : Fin 3), retained s i ≠ s := by decide
  have pick (i : Fin 3) : ∃ t u : Bool,
      |offset (side (a 0) t ^ 4 * side (a 1) u ^ 4 * (a 2)^2)| =
      |directions x y (retained s i)| := by
    let j := retained s i
    obtain ⟨t,u,E⟩ := oriented (P:=a 0) (Q:=a 1) (R:=a 2)
      (ext0 j (away s i)) (ext1 j (away s i)) (rExt j (away s i))
    exact ⟨t,u,E.trans (rep j)⟩
  choose t u F using pick
  have both : ((p 0:ℤ)*(p 1:ℤ))^2 ∣ directions x y s := by
    have D := shared_offset_dvd (W:=block (a 2) 2 (I s 2)) (N 0) (N 1) sp sq'
    have E := abs_eq_abs.mp (rep s).symm
    rcases E with h | h <;> rw [h]
    · exact D
    · exact dvd_neg.mpr D
  have pd : (↑(p 0 ^ 2):ℤ) ∣ directions x y s := by
    push_cast
    exact (by rw [mul_pow]; exact dvd_mul_right _ _ : (p 0:ℤ)^2 ∣ ((p 0:ℤ)*(p 1:ℤ))^2).trans both
  have qd : (↑(p 1 ^ 2):ℤ) ∣ directions x y s := by
    push_cast
    exact (by rw [mul_pow]; exact dvd_mul_left _ _ : (p 1:ℤ)^2 ∣ ((p 0:ℤ)*(p 1:ℤ))^2).trans both
  have inj := (MagicNumbers.magnitudes_of_fits distinct (w:=fun j => fullWord a depths (I j))
    ⟨Or.inl ⟨rep 0,rep 1⟩,Or.inl ⟨rep 2,rep 3⟩⟩).2
  have inj' : Function.Injective (fun j => |directions x y j|) := fun i j E =>
    inj ((rep i).trans (E.trans (rep j).symm))
  have ne {i j : Fin 3} (n : i≠j) : p i≠p j := fun eq => n (H.different eq)
  have p4 (i : Fin 3) : p i%4=1 :=
    primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
  have po (i : Fin 3) : p i%2=1 := by have := p4 i; omega
  have J := retained_comparisons (H.prime 0) (H.prime 1) (H.prime 2)
    (ne (by decide)) (ne (by decide)) (po 0) (po 1) (N 0) (N 1) (N 2)
      edge pd qd inj' F
  exact ⟨J,joint_prime_conditions (H.prime 0) (H.prime 1) (ne (by decide))
    (p4 0) (p4 1) (N 0) (N 1) J⟩

theorem square_conditions {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s : Fin 4} (edge : 2 ≤ s.val) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3)
    (rExt : ∀ j, j≠s → I j 2=0 ∨ I j 2=2) :
    Joint (p 0) (p 1) (a 0) (a 1) ∧ PrimeConditions (p 0) (p 1) := by
  have root : e = p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 1 := H.center
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center root
    (H.prime 0) (H.prime 1) (H.prime 2) (by decide)
  let x := g 0 0 - g 1 1
  let y := g 0 2 - g 1 1
  have board : g = grid ((e:ℤ)^2) x y := ((lines_iff g line).mp lines).2.trans
    (congrArg (fun m => grid m x y) center)
  exact grid_conditions H (x:=x) (y:=y) (by rwa [← board]) (by rwa [← board])
    (by rwa [← board]) N bound rep edge sp sq' rExt


#print axioms signed_coefficients
#print axioms same_side_equation
#print axioms retained_comparisons
#print axioms joint_prime_conditions
#print axioms square_conditions
end ThreePrimeResidual.SharedEdge

