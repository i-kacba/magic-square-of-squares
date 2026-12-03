import MagicSquareResearch.WitnessCubedTwoFree

/-! Elimination and a physical obstruction modulo seven at exponents (2,2,1). -/
namespace MagicSquareCenter.Witness.DoubleInteriorTwoFree

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (signedG)
open ResidualFourBlock (determinant determinant_needed)

def part (p : G) (t : ℕ) := (Physical.block p 4 t)^2

def stripped (p X : G) (t u : ℕ) := part p t * Physical.block X 4 u

theorem square_part (q : G) (u : ℕ) : Physical.block (q^2) 4 u = part q u := by
  simp [part,Physical.block,star_pow,mul_pow,←pow_mul,Nat.mul_comm]

theorem oriented_word (p q r : G) (t u : ℕ) :
    r^4*stripped p (q^2) t u = (ThreeBlock.fullWord ![p,q,r] ![2,2,1] ![t,u,2])^2 := by
  rw [stripped,square_part]
  change r^4*(part p t*part q u) =
    (Physical.block p 4 t*Physical.block q 4 u*Physical.block r 2 2)^2
  simp [part,Physical.block,mul_pow,←pow_mul]
  ring

theorem determinant_required {p q r : G} {t u : Fin 4 → ℕ} {a b : ℤ}
    (hr : r≠0) (align : ∀ j, |(r^4*stripped p (q^2) (t j) (u j)).im|=|directions a b j|) :
    ∃ signs : Fin 4 → Bool,
      determinant (fun j => signedG (signs j) (stripped p (q^2) (t j) (u j)))=0 := by
  have pick (j : Fin 4) : ∃ s : Bool,
      (r^4*signedG s (stripped p (q^2) (t j) (u j))).im=directions a b j := by
    rcases abs_eq_abs.mp (align j) with H|H
    · exact ⟨true,by simpa [signedG] using H⟩
    · exact ⟨false,by simpa [signedG,mul_neg,Zsqrtd.im_neg] using congrArg Neg.neg H⟩
  choose s hs using pick
  exact ⟨s,determinant_needed (pow_ne_zero _ hr) hs⟩

private abbrev F := ZMod 7

private def reduce (z : G) : F × F := (z.re,z.im)

private def times (a b : F × F) : F × F := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

private def conj (a : F × F) : F × F := (a.1,-a.2)

private def pow (a : F × F) : ℕ → F × F
  | 0 => (1,0)
  | n+1 => times (pow a n) a

private theorem reduce_mul (a b : G) : reduce (a*b)=times (reduce a) (reduce b) := by
  simp [reduce,times,Zsqrtd.re_mul,Zsqrtd.im_mul,sub_eq_add_neg]

private theorem reduce_star (a : G) : reduce (star a)=conj (reduce a) := by
  simp [reduce,conj,Zsqrtd.im_star]

private theorem reduce_pow (a : G) (n : ℕ) : reduce (a^n)=pow (reduce a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,reduce_mul,ih,pow]

private def axis (v neg : Bool) (k : F) : F × F :=
  let m := if neg then -k else k
  if v then (0,m) else (m,0)

private theorem axis_prod (v w s t : Bool) (k l : F) :
    times (axis v s k) (axis w t l)=axis (v ^^ w) (s ^^ t ^^ (v && w)) (k*l) := by
  cases v <;> cases w <;> cases s <;> cases t <;> simp [axis,times]

private def OnAxis (v : Bool) (k : F) (z : G) : Prop := ∃ s, reduce z=axis v s k

private theorem axis_mul {v w : Bool} {k l : F} {a b : G}
    (ha : OnAxis v k a) (hb : OnAxis w l b) : OnAxis (v ^^ w) (k*l) (a*b) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  exact ⟨_,(reduce_mul a b).trans (by rw [hs,ht,axis_prod])⟩

private def blockMod (a : F × F) (n t : ℕ) : F × F :=
  pow (times (pow a t) (pow (conj a) (n-t))) 2

private theorem block_reduce (a : G) (n t : ℕ) :
    reduce ((Physical.block a n t)^2)=blockMod (reduce a) n t := by
  simp only [Physical.block,blockMod,reduce_pow,reduce_mul,reduce_star]

private theorem depth_two_table : ∀ x y : F, (x,y)≠(0,0) → (pow (x,y) 4).1=0 →
    ∃ k : F, k≠0 ∧
      (∀ j : Fin 5, ∃ s : Bool, blockMod (x,y) 4 j.val=axis (decide (j=1 ∨ j=3)) s k) := by
  decide +kernel

private theorem full_table : ∀ x y : F, (x,y)≠(0,0) →
    ∃ (v : Bool) (k : F), k≠0 ∧
      (∀ j : Fin 3, j=0 ∨ j=2 → ∃ s : Bool, blockMod (x,y) 2 j.val=axis v s k) := by
  decide +kernel

private def Allowed (v : Bool) (k x : F) : Prop := if v then x=k ∨ x= -k else x=0

private theorem allowed_neg (v : Bool) (k x : F) : Allowed v k (-x) ↔ Allowed v k x := by
  cases v <;> simp [Allowed,neg_eq_iff_eq_neg,or_comm]

private theorem allowed_of_abs {v : Bool} {k : F} {z : G} {x : ℤ}
    (h : OnAxis v k z) (m : |z.im|=|x|) : Allowed v k (x:F) := by
  obtain ⟨s,S⟩ := h
  have D : Allowed v k (z.im:F) := by
    have I := congrArg Prod.snd S
    cases v <;> cases s <;> simp_all [reduce,axis,Allowed]
  rcases abs_eq_abs.mp m with E|E
  · simpa only [E] using D
  · simpa only [E,Int.cast_neg,allowed_neg] using D

private def modDirections (a b : F) : Fin 4 → F := ![a,b,a+b,a-b]

set_option maxRecDepth 8192 in
private theorem two_toggles : ∀ j k : Fin 4, j≠k → ∀ (v : Bool) (m a b : F), m≠0 →
    (∀ i, Allowed (v ^^ decide (i=j ∨ i=k)) m (modDirections a b i)) → False := by
  intro j
  fin_cases j <;> unfold Allowed <;> decide +kernel

def HasInterior (t : Fin 4 → ℕ) (j : Fin 4) : Prop :=
  (t j=1 ∨ t j=3) ∧ ∀ i, i≠j → t i=0 ∨ t i=4

private theorem depth_axes {p : G} (hp : ((p.re:F),(p.im:F))≠(0,0))
    (vp : ((p^4).re:F)=0) {t : Fin 4 → ℕ} {j : Fin 4} (shape : HasInterior t j) :
    ∃ k : F, k≠0 ∧ ∀ i, OnAxis (decide (i=j)) k (part p (t i)) := by
  have V : (pow (reduce p) 4).1=0 := by rw [←reduce_pow]; exact vp
  obtain ⟨k,hk,A⟩ := depth_two_table p.re p.im hp V
  refine ⟨k,hk,?_⟩
  intro i
  have b : t i<5 := by
    by_cases h : i=j
    · subst i; obtain ⟨h,_⟩ := shape; omega
    · have h' := shape.2 i h; omega
  let l : Fin 5 := ⟨t i,b⟩
  have E : (l=1 ∨ l=3) ↔ i=j := by
    have e1 : l=1 ↔ t i=1 := Fin.ext_iff
    have e3 : l=3 ↔ t i=3 := Fin.ext_iff
    rw [e1,e3]
    constructor
    · intro h; by_contra n; have ex := shape.2 i n; omega
    · intro e; subst i; exact shape.1
  obtain ⟨s,S⟩ := A l
  refine ⟨s,?_⟩
  rw [part,block_reduce]
  have e : decide (l=1 ∨ l=3)=decide (i=j) := by
    by_cases h : i=j
    · simp [h,E.mpr h]
    · have no : ¬ (l=1 ∨ l=3) := fun H => h (E.mp H)
      simp [h,no]
  have L : l.val=t i := rfl
  rw [←L,←e]
  unfold reduce
  exact S

/-- Different interior columns are obstructed whenever both depth-two
generators have vertical fourth power modulo seven. All extreme signs are free. -/
theorem physical_mod7 {p q r : G} {I : ThreeBlock.Indices} {a b : ℤ} {j k : Fin 4}
    (hp : ((p.re:F),(p.im:F))≠(0,0)) (hq : ((q.re:F),(q.im:F))≠(0,0))
    (hr : ((r.re:F),(r.im:F))≠(0,0)) (vp : ((p^4).re:F)=0) (vq : ((q^4).re:F)=0)
    (diff : j≠k) (sp : HasInterior (fun i => I i 0) j) (sq : HasInterior (fun i => I i 1) k)
    (extreme : ∀ i, I i 2=0 ∨ I i 2=2)
    (align : ThreeBlock.Represents ![p,q,r] ![2,2,1] I a b) : False := by
  obtain ⟨M,hM,P⟩ := depth_axes hp vp sp
  obtain ⟨N,hN,Q⟩ := depth_axes hq vq sq
  obtain ⟨v,L,hL,R⟩ := full_table r.re r.im hr
  have nz : (M*N)*L≠0 := by
    have E : ∀ x y : F, x≠0 → y≠0 → x*y≠0 := by decide +kernel
    exact E _ _ (E _ _ hM hN) hL
  apply two_toggles j k diff v ((M*N)*L) a b nz
  intro i
  have ext := extreme i
  have bnd : I i 2<3 := by omega
  let l : Fin 3 := ⟨I i 2,bnd⟩
  have H : l=0 ∨ l=2 := by
    have e0 : l=0 ↔ I i 2=0 := Fin.ext_iff
    have e2 : l=2 ↔ I i 2=2 := Fin.ext_iff
    simpa only [e0,e2] using ext
  have A : OnAxis v L ((Physical.block r 2 (I i 2))^2) := by
    obtain ⟨s,S⟩ := R l H
    exact ⟨s,(block_reduce r 2 (I i 2)).trans S⟩
  have B := axis_mul (axis_mul (P i) (Q i)) A
  have phase : ((decide (i=j) ^^ decide (i=k)) ^^ v) = (v ^^ decide (i=j ∨ i=k)) := by
    by_cases h : i=j <;> by_cases g : i=k
    · exact (diff (h.symm.trans g)).elim
    all_goals cases v <;> simp [h,g,diff,Ne.symm diff]
  rw [phase] at B
  have projection := allowed_of_abs B (show
      |(part p (I i 0)*part q (I i 1)*(Physical.block r 2 (I i 2))^2).im|=|directions a b i| from by
    simpa [ThreeBlock.Represents,ThreeBlock.fullWord,offset,part,mul_pow] using align i)
  fin_cases i <;> simpa [modDirections,directions] using projection

private def controlWords (X : G) (j : Fin 4) : G :=
  signedG (![true,true,false,true] j) (stripped ⟨2,1⟩ X (![3,4,0,4] j) (![3,4,4,0] j))

private def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![15625,19375,10625],![10625,15625,19375],![19375,10625,15625]]

theorem recovery_control :
    let Q : G := ⟨2,1⟩
    let R : G := ⟨3,-4⟩
    let g := grid 244140625 0 (-131250000)
    Q^2=⟨3,4⟩ ∧ R^4=⟨-527,336⟩ ∧
    determinant (controlWords (Q^2))=0 ∧
    (∀ j, (R^4*controlWords (Q^2) j).im=directions 0 (-131250000) j) ∧
    (∀ i j, 0<g i j ∧ g i j=(controlRoots i j)^2) ∧
    Lines g 732421875 ∧ g 0 0=g 1 1 := by
  unfold Lines
  decide +kernel

#print axioms square_part
#print axioms oriented_word
#print axioms determinant_required
#print axioms physical_mod7
#print axioms recovery_control

end MagicSquareCenter.Witness.DoubleInteriorTwoFree
