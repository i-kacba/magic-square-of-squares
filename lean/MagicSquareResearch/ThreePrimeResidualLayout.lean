import MagicSquareResearch.ThreePrimeResidualSplit

namespace ThreePrimeResidual
open GaussianInt

/-- Independent orientation of each diagonal or axial pair. Interchanging the
two edges amounts to reversing the orientation chosen for the second corner. -/
def Layout {R : Type*} [Ring R] (a b c d : R) : Prop :=
  ∃ u v, PM u a ∧ PM v b ∧ PM c (u+v) ∧ PM d (u-v)

def offset (w : G) := (w^2).im

def c0 (a b c : G) := (star a)^4*(b*star b)*(star c)^2
def c1 (a b c : G) := (star a)^4*(star b)^2*c^2
def e2 (t : Bool) (a b c : G) := a*(star a)^3*(if t then b^2 else (star b)^2)*(c*star c)
def e3 (a b c : G) := (star a)^4*b^2*c^2

def diff {R : Type*} [CommRing R] (f : G →+* R) (w : G) :=
  f w ^ 2 - f (star w) ^ 2

theorem diff_eq {R : Type*} [CommRing R] (f : G →+* R) (w : G) :
    diff f w = f (⟨0,2⟩ : G) * (offset w : ℤ) := by
  have E : w^2-star (w^2) = (⟨0,2⟩ : G) * ((offset w : ℤ):G) := by
    unfold offset
    generalize w^2=z
    change z-star z=(⟨0,2⟩:G)*((z.im:ℤ):G)
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  simpa [diff,sub_eq_add_neg,star_pow] using congrArg f E

private theorem scalePM {R : Type*} [CommRing R] (k : R) {x y : ℤ} (h : PM x y) :
    PM (k*x) (k*y) := by rcases h with h|h <;> simp [h,PM]

theorem layout_diff {a b c d : G} (h : Layout (offset a) (offset b) (offset c) (offset d))
    {R : Type*} [CommRing R] (f : G →+* R) :
    Layout (diff f a) (diff f b) (diff f c) (diff f d) := by
  obtain ⟨u,v,hu,hv,hc,hd⟩ := h
  simp only [diff_eq]
  let k := f (⟨0,2⟩ : G)
  refine ⟨k*u,k*v,scalePM k hu,scalePM k hv,?_,?_⟩
  · simpa only [Int.cast_add,mul_add] using scalePM k hc
  · simpa only [Int.cast_sub,mul_sub] using scalePM k hd

theorem corner_zero {R : Type*} [CommRing R] {a b c d : R} (h : Layout a b c d) (ha : a=0) :
    PM b c ∧ PM b d := by
  obtain ⟨u,v,hu,hv,hc,hd⟩ := h
  rcases hu with hu|hu <;> simp [ha] at hu <;> subst u <;>
    simp [PM] at hv hc hd ⊢ <;> grind
theorem edge_zero {R : Type*} [CommRing R] {a b c d : R} (h : Layout a b c d) (hc : c=0) :
    PM a b := by
  obtain ⟨u,v,hu,hv,hc',_⟩ := h
  rcases hc' with h|h <;> rw [hc] at h <;> rcases hu with hu|hu <;> rcases hv with hv|hv <;>
    subst u <;> subst v <;> unfold PM <;> grind

theorem norm_units {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (ne : s≠t) {w : G}
    (hn : normZ w=(t:ℤ)) (f : G →+* ZMod (s^2)) :
    IsUnit (f w) ∧ IsUnit (f (star w)) := by
  have n : (↑(normZ w):G)=w*star w := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have u := (ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (by decide) (a:=t)).2
    (fun h => ne ((Nat.dvd_prime ht).mp h |>.resolve_left hs.ne_one))
  have eqn := congrArg f n
  change f ((normZ w:ℤ):G) = f (w*star w) at eqn
  rw [map_intCast,map_mul,hn,Int.cast_natCast] at eqn
  have both : IsUnit (f w * f (star w)) := eqn ▸ u
  exact ⟨isUnit_of_mul_isUnit_left both,isUnit_of_mul_isUnit_right both⟩

theorem pm_cancel {R : Type*} [CommRing R] {x y k : R} (hu : IsUnit k)
    (h : PM (x*k) (y*k)) : PM x y := by
  rcases h with h|h
  · exact Or.inl (hu.mul_left_inj.mp h)
  · exact Or.inr (hu.mul_left_inj.mp (by simpa using h))

theorem pm_square_product {R : Type*} [CommRing R] {x y z : R}
    (h : PM x y) (k : PM x z) : PM (x*z) (y^2) := by
  unfold PM at *
  grind

theorem diff_coords {s : ℕ} (hs : s.Prime) (odd : s % 2 = 1) (f : G →+* ZMod (s^2))
    {w : G} (rel : PM (f w) (f (star w))) :
    (↑(s^2):ℤ) ∣ w.re ∨ (↑(s^2):ℤ) ∣ w.im := by
  have two : IsUnit (2 : ZMod (s^2)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (a:=2) (by decide)).2
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    have := hs.two_le
    omega
  let I : G := ⟨0,1⟩
  have II : I * (-I) = 1 := by decide
  have fi : IsUnit (f I) := IsUnit.of_mul_eq_one (f (-I)) (by simpa only [map_mul,map_one] using congrArg f II)
  rcases rel with h|h
  · right
    have eqn : w-star w= (2:G)*I*(w.im:ℤ) := by ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
    have zero := congrArg f eqn
    simp only [map_sub,map_mul,map_ofNat,map_intCast,h,sub_self] at zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((two.mul fi).mul_right_inj.mp (by simpa using zero.symm))
  · left
    have eqn : w+star w=(2:G)*(w.re:ℤ) := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
    have zero := congrArg f eqn
    simp only [map_add,map_mul,map_ofNat,map_intCast,h,neg_add_cancel] at zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (two.mul_right_inj.mp (by simpa using zero.symm))

#print axioms diff_coords
end ThreePrimeResidual
