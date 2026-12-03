import MagicSquareResearch.WitnessDoubleInteriorTwoFree

/-! Complete modulo-seven exclusion of the single interior edge at P = 8 ± 3i. -/
namespace MagicSquareCenter.Witness.FourPrimeOddInterior

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary

def depthPart (p : G) (t : ℕ) : G := (Physical.block p 4 t)^2

def rawSquare (p q r s : G) (t : ℕ) (a b c : Bool) : G :=
  depthPart p t * side a (q^4) * side b (r^4) * side c (s^4)

def rawWord (p q r s : G) (t : ℕ) (a b c : Bool) : G :=
  Physical.block p 4 t * Physical.block q 2 (if a then 2 else 0) *
    Physical.block r 2 (if b then 2 else 0) * Physical.block s 2 (if c then 2 else 0)

theorem rawSquare_eq (p q r s : G) (t : ℕ) (a b c : Bool) :
    rawSquare p q r s t a b c = (rawWord p q r s t a b c)^2 := by
  cases a <;> cases b <;> cases c <;>
    simp [rawSquare, rawWord, depthPart, Physical.block, side, mul_pow, ←pow_mul, star_pow]

def orientIndex (t : ℕ) (s : Bool) : ℕ := if s then t else 4-t

def orientSign (b s : Bool) : Bool := if s then b else !b

private theorem flip_part (p : G) {t : ℕ} (ht : t≤4) :
    star (depthPart p t)=depthPart p (4-t) := by
  simp [depthPart,Physical.block,star_pow,star_mul,show 4-(4-t)=t by omega]

/-- Orient the last extreme column at the positive fourth power. -/
theorem normalize_square (p q r s : G) {t : ℕ} (ht : t≤4) (a b c : Bool) :
    side c (rawSquare p q r s t a b c) =
      rawSquare p q r s (orientIndex t c) (orientSign a c) (orientSign b c) true := by
  cases a <;> cases b <;> cases c <;>
    simp [rawSquare,orientIndex,orientSign,side,star_mul,flip_part p ht] <;> ac_rfl

theorem normalize_absolute (p q r s : G) {t : ℕ} (ht : t≤4) (a b c : Bool) :
    |(rawSquare p q r s (orientIndex t c) (orientSign a c) (orientSign b c) true).im| =
      |(rawSquare p q r s t a b c).im| := by
  rw [←normalize_square p q r s ht]
  cases c <;> simp [side,Zsqrtd.im_star]

def Extreme (t : ℕ) : Prop := t=0 ∨ t=4
def Interior (t : ℕ) : Prop := t=1 ∨ t=3

def EdgeShape (t : Fin 4 → ℕ) : Prop :=
  Extreme (t 0) ∧ Extreme (t 1) ∧
    ((Interior (t 2) ∧ Extreme (t 3)) ∨ (Extreme (t 2) ∧ Interior (t 3)))

private theorem edge_bound {t : Fin 4 → ℕ} (shape : EdgeShape t) (i : Fin 4) : t i≤4 := by
  obtain ⟨h0,h1,h23⟩ := shape
  have E {j : ℕ} (h : Extreme j) : j≤4 := by
    rcases h with rfl|rfl <;> decide
  have I {j : ℕ} (h : Interior j) : j≤4 := by
    rcases h with rfl|rfl <;> decide
  have h2 : t 2≤4 := h23.elim (fun h => I h.1) (fun h => E h.1)
  have h3 : t 3≤4 := h23.elim (fun h => E h.2) (fun h => I h.2)
  fin_cases i
  · exact E h0
  · exact E h1
  · exact h2
  · exact h3

private theorem orient_extreme {t : ℕ} (h : Extreme t) (s : Bool) :
    Extreme (orientIndex t s) := by
  rcases h with h|h <;> cases s <;> simp [Extreme,orientIndex,h]

private theorem orient_interior {t : ℕ} (h : Interior t) (s : Bool) :
    Interior (orientIndex t s) := by
  rcases h with h|h <;> cases s <;> simp [Interior,orientIndex,h]

theorem orient_shape {t : Fin 4 → ℕ} (h : EdgeShape t) (s : Fin 4 → Bool) :
    EdgeShape (fun i => orientIndex (t i) (s i)) := by
  obtain ⟨h0,h1,h23⟩ := h
  refine ⟨orient_extreme h0 _,orient_extreme h1 _,?_⟩
  rcases h23 with ⟨h2,h3⟩|⟨h2,h3⟩
  · exact Or.inl ⟨orient_interior h2 _,orient_extreme h3 _⟩
  · exact Or.inr ⟨orient_extreme h2 _,orient_interior h3 _⟩

private abbrev F := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def image (z : G) : F × F := (z.re,z.im)

private def axis (vertical neg : Bool) (k : F) : F × F :=
  let m := if neg then -k else k
  if vertical then (0,m) else (m,0)

private def OnAxis (z : G) (v : Bool) (m : F) : Prop := ∃ n, image z=axis v n m

def magnitude (z : G) : F := ((z.re:F)^2+(z.im:F)^2)^2

private theorem image_mul (u v : G) : image (u*v) =
    ((image u).1*(image v).1-(image u).2*(image v).2,
     (image u).1*(image v).2+(image u).2*(image v).1) := by
  simp [image,Zsqrtd.re_mul,Zsqrtd.im_mul,sub_eq_add_neg]

private theorem axis_mul {u v : G} {a b : Bool} {r s : F}
    (hu : OnAxis u a r) (hv : OnAxis v b s) : OnAxis (u*v) (a ^^ b) (r*s) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  refine ⟨i ^^ j ^^ (a && b),?_⟩
  rw [image_mul,hi,hj]
  cases a <;> cases b <;> cases i <;> cases j <;> simp [axis]

private theorem axis_side {z : G} {v : Bool} {m : F} (b : Bool)
    (h : OnAxis z v m) : OnAxis (side b z) v m := by
  obtain ⟨n,hn⟩ := h
  cases b
  · refine ⟨n ^^ v,?_⟩
    change image (star z)=_
    have E : image (star z) = ((image z).1,-(image z).2) := by
      simp [image,Zsqrtd.im_star]
    rw [E,hn]
    cases v <;> cases n <;> simp [axis]
  · exact ⟨n,hn⟩

private theorem fourth_table : ∀ x y : F, ∃ v n : Bool,
    (x^4-6*x^2*y^2+y^4,4*x*y*(x^2-y^2))=axis v n ((x^2+y^2)^2) := by
  decide +kernel

private theorem fourth_axis (z : G) : ∃ v, OnAxis (z^4) v (magnitude z) := by
  have E : image (z^4) =
      ((z.re:F)^4-6*(z.re:F)^2*(z.im:F)^2+(z.im:F)^4,
       4*(z.re:F)*(z.im:F)*((z.re:F)^2-(z.im:F)^2)) := by
    rw [show z^4=(z*z)*(z*z) by ring]
    rw [image_mul,image_mul z z]
    simp only [image]
    congr 1 <;> ring
  simpa only [E,OnAxis,magnitude] using fourth_table z.re z.im

def p73 (e : Bool) : G := side e ⟨8,3⟩

private theorem p73_table : ∀ (e : Bool) (i : Fin 5),
    OnAxis (depthPart (p73 e) i.val) (decide (i.val=1 ∨ i.val=3)) 4 := by
  unfold OnAxis
  decide +kernel

private theorem p73_extreme {t : ℕ} (e : Bool) (h : Extreme t) :
    OnAxis (depthPart (p73 e) t) false 4 := by
  rcases h with h|h
  · simpa [h] using p73_table e 0
  · simpa [h] using p73_table e 4

private theorem p73_interior {t : ℕ} (e : Bool) (h : Interior t) :
    OnAxis (depthPart (p73 e) t) true 4 := by
  rcases h with h|h
  · simpa [h] using p73_table e 1
  · simpa [h] using p73_table e 3

private def Allowed (v : Bool) (m x : F) : Prop := if v then x=m ∨ x= -m else x=0

private theorem axis_abs {z : G} {d : ℤ} {v : Bool} {m : F}
    (h : OnAxis z v m) (ha : |z.im|=|d|) : Allowed v m (d:F) := by
  obtain ⟨n,E⟩ := h
  have O : Allowed v m (z.im:F) := by
    have I := congrArg Prod.snd E
    cases v <;> cases n <;> simp_all [image,axis,Allowed]
  rcases abs_eq_abs.mp ha with H|H
  · simpa only [H] using O
  · rw [H,Int.cast_neg] at O
    cases v <;> simpa [Allowed,neg_eq_iff_eq_neg,or_comm] using O

private theorem edge_table : ∀ (v t : Bool) (k a b : F), k≠0 →
    Allowed v k a → Allowed v k b →
    Allowed (v ^^ t) k (a+b) → Allowed (v ^^ !t) k (a-b) → False := by
  unfold Allowed
  decide +kernel

private theorem excluded_normalized {e : Bool} {q r s : G} {t : Fin 4 → ℕ}
    {m n : Fin 4 → Bool} {a b : ℤ}
    (shape : EdgeShape t) (hq : magnitude q≠0) (hr : magnitude r≠0) (hs : magnitude s≠0)
    (aligned : ∀ i, |(rawSquare (p73 e) q r s (t i) (m i) (n i) true).im|
      = |directions a b i|) : False := by
  obtain ⟨vq,Q⟩ := fourth_axis q
  obtain ⟨vr,R⟩ := fourth_axis r
  obtain ⟨vs,S⟩ := fourth_axis s
  let k := ((4*magnitude q)*magnitude r)*magnitude s
  have hk : k≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hq) hr) hs
  let v := (vq ^^ vr) ^^ vs
  have eq0 : (((false ^^ vq) ^^ vr) ^^ vs) = v := by
    cases vq <;> cases vr <;> cases vs <;> rfl
  have eq1 : (((true ^^ vq) ^^ vr) ^^ vs) = (v ^^ true) := by
    cases vq <;> cases vr <;> cases vs <;> rfl
  have all (i : Fin 4) (u : Bool) (h : OnAxis (depthPart (p73 e) (t i)) u 4) :
      Allowed (((u ^^ vq) ^^ vr) ^^ vs) k (directions a b i:F) :=
    axis_abs (axis_mul (axis_mul (axis_mul h (axis_side (m i) Q)) (axis_side (n i) R))
      (axis_side true S)) (aligned i)
  have ex (i : Fin 4) (h : Extreme (t i)) : Allowed v k (directions a b i:F) := by
    rw [←eq0]
    exact all i false (p73_extreme e h)
  have mid (i : Fin 4) (h : Interior (t i)) : Allowed (v ^^ true) k (directions a b i:F) := by
    rw [←eq1]
    exact all i true (p73_interior e h)
  obtain ⟨h0,h1,h23⟩ := shape
  have A : Allowed v k (a:F) := by simpa [directions] using ex 0 h0
  have B : Allowed v k (b:F) := by simpa [directions] using ex 1 h1
  have same : (v ^^ false)=v := by cases v <;> rfl
  rcases h23 with ⟨h2,h3⟩|⟨h2,h3⟩
  · exact edge_table v true k a b hk A B
      (by simpa [directions] using mid 2 h2)
      (by simpa [directions,same] using ex 3 h3)
  · exact edge_table v false k a b hk A B
      (by simpa [directions,same] using ex 2 h2)
      (by simpa [directions] using mid 3 h3)

/-- All original extreme signs and both odd interior indices are covered.
The other three blocks have arbitrary height and nonzero norms modulo seven. -/
theorem no_p73_interior_edge {e : Bool} {q r s : G} {t : Fin 4 → ℕ}
    {m n z : Fin 4 → Bool} {a b : ℤ}
    (shape : EdgeShape t) (hq : magnitude q≠0) (hr : magnitude r≠0) (hs : magnitude s≠0)
    (aligned : ∀ i, |(rawSquare (p73 e) q r s (t i) (m i) (n i) (z i)).im|
      = |directions a b i|) : False := by
  apply excluded_normalized (orient_shape shape z) hq hr hs
  intro i
  rw [normalize_absolute (p73 e) q r s (edge_bound shape i)]
  exact aligned i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem norm73_table : ∀ i j : Fin 17,
    let x := (i.val:ℤ)-8
    let y := (j.val:ℤ)-8
    x^2+y^2=73 → ∃ e : Bool, ∀ k : Fin 5,
      depthPart ⟨x,y⟩ k.val = depthPart (p73 e) k.val := by
  decide +kernel

private theorem coordinate_bound (x y : ℤ) (h : x^2+y^2=73) : -8≤x ∧ x≤8 := by
  constructor
  · by_contra! n
    have a : 0≤ -x-9 := by omega
    have b : 0≤ -x+9 := by omega
    nlinarith [mul_nonneg a b, sq_nonneg y]
  · by_contra! n
    have a : 0≤x-9 := by omega
    have b : 0≤x+9 := by omega
    nlinarith [mul_nonneg a b, sq_nonneg y]

theorem normalize_norm73 (p : G) (h : normZ p=73) :
    ∃ e : Bool, ∀ t : ℕ, t≤4 → depthPart p t=depthPart (p73 e) t := by
  have E : p.re^2+p.im^2=73 := by simpa [normZ,pow_two] using h
  obtain ⟨xl,xh⟩ := coordinate_bound p.re p.im E
  obtain ⟨yl,yh⟩ := coordinate_bound p.im p.re (by simpa [add_comm] using E)
  let i : Fin 17 := ⟨(p.re+8).toNat,by omega⟩
  let j : Fin 17 := ⟨(p.im+8).toNat,by omega⟩
  have x : (i.val:ℤ)-8=p.re := by dsimp [i]; omega
  have y : (j.val:ℤ)-8=p.im := by dsimp [j]; omega
  obtain ⟨e,H⟩ := norm73_table i j (by rw [x,y]; exact E)
  refine ⟨e,fun t ht => ?_⟩
  have eqP : (⟨(i.val:ℤ)-8,(j.val:ℤ)-8⟩:G)=p := by
    ext <;> assumption
  have I := H ⟨t,by omega⟩
  rwa [eqP] at I

/-- An exclusion at every Gaussian generator of norm 73, with all original
edge placements, all simple signs and no height bound on the other factors. -/
theorem no_norm73_physical_edge {p q r s : G} {t : Fin 4 → ℕ}
    {m n z : Fin 4 → Bool} {a b : ℤ}
    (hp : normZ p=73) (shape : EdgeShape t)
    (hq : magnitude q≠0) (hr : magnitude r≠0) (hs : magnitude s≠0)
    (aligned : ∀ i, |offset (rawWord p q r s (t i) (m i) (n i) (z i))|
      = |directions a b i|) : False := by
  obtain ⟨e,E⟩ := normalize_norm73 p hp
  apply no_p73_interior_edge (e:=e) shape hq hr hs
  intro i
  have H := aligned i
  rw [offset,←rawSquare_eq] at H
  simpa only [rawSquare,E (t i) (edge_bound shape i)] using H

private def ctrlP : G := ⟨2,1⟩
private def ctrlQ : G := ⟨2,-1⟩
private def ctrlIndex : Fin 4 → ℕ := ![3,0,0,4]
private def ctrlQsign : Fin 4 → Bool := ![true,true,false,true]
private def ctrlRsign : Fin 4 → Bool := ![true,false,true,true]

private def ctrlStrip (Z : G) (i : Fin 4) :=
  depthPart ctrlP (ctrlIndex i) * side (ctrlQsign i) (ctrlQ^4) * side (ctrlRsign i) Z

private def ctrlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![3125,4375,625],![625,3125,4375],![4375,625,3125]]

/-- Recovery control at overlapping prime norms, with the original Gaussian words. -/
theorem physical_recovery_control :
    let Z := ctrlQ^4
    let W := ctrlP^4
    let g := grid 9765625 0 (-9375000)
    Z=⟨-7,-24⟩ ∧ W=⟨-7,24⟩ ∧
    ResidualFourBlock.determinant (ctrlStrip 1)≠0 ∧
    ResidualFourBlock.determinant (ctrlStrip Z)=0 ∧
    (ResidualFourBlock.errors (ctrlStrip Z)).1≠0 ∧
    (∀ i, offset (rawWord ctrlP ctrlQ ctrlQ ctrlP (ctrlIndex i)
      (ctrlQsign i) (ctrlRsign i) true)=directions 0 (-9375000) i) ∧
    (∀ i j, 0<g i j ∧ g i j=(ctrlRoots i j)^2) ∧
    Lines g 29296875 ∧ g 0 0=g 1 1 := by
  unfold Lines
  decide +kernel

#print axioms physical_recovery_control
#print axioms normalize_norm73
#print axioms no_norm73_physical_edge
#print axioms normalize_absolute
#print axioms orient_shape
#print axioms no_p73_interior_edge

end MagicSquareCenter.Witness.FourPrimeOddInterior

