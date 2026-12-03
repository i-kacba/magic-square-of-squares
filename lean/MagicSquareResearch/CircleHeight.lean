import MagicSquareResearch.PairedCircles
import MagicSquareResearch.ResidueBranches
import MagicSquareResearch.DenominatorHeight

/-! The hypotenuses of two primitive rational-circle representatives recover
the primitive center and detect exactly its primes dividing an edge offset. -/

namespace MagicSquareCircleHeight
open MagicSquareCenter MagicSquareCirclePair

structure Triangle where
  a : ℤ
  b : ℤ
  h : ℕ
  pos : 0 < h
  circle : a^2+b^2=(h:ℤ)^2
  primitive : ∀ p : ℕ, p.Prime → ¬((p:ℤ) ∣ a ∧ (p:ℤ) ∣ b)

theorem lift_circle {x y : ℚ} (circ : x^2+y^2=1) :
    ∃ T : Triangle, (T.a:ℚ)=T.h*x ∧ (T.b:ℚ)=T.h*y := by
  obtain ⟨n,z,hn,hz,minimal⟩ := MagicSquareEdgeDescent.least_scale ![x,y,x,y]
  have ax : (z 0:ℚ)=n*x := by simpa using hz 0
  have by' : (z 1:ℚ)=n*y := by simpa using hz 1
  have circ' : (z 0)^2+(z 1)^2=(n:ℤ)^2 := by
    have e : (z 0:ℚ)^2+(z 1:ℚ)^2=(n:ℚ)^2 := by
      rw [ax,by']; linear_combination (n:ℚ)^2*circ
    exact_mod_cast e
  refine ⟨⟨z 0,z 1,n,hn,circ',?_⟩,ax,by'⟩
  intro p hp hyp
  have pi := Nat.prime_iff_prime_int.mp hp
  have dn : (p:ℤ) ∣ (n:ℤ)^2 := circ' ▸ dvd_add (dvd_pow hyp.1 (by decide : 2 ≠ 0)) (dvd_pow hyp.2 (by decide : 2 ≠ 0))
  apply minimal p hp (by exact_mod_cast pi.dvd_of_dvd_pow dn)
  have ex : z 2=z 0 := by exact_mod_cast (show (z 2 : ℚ) = z 0 by simpa [ax] using hz 2)
  have ey : z 3=z 1 := by exact_mod_cast (show (z 3 : ℚ) = z 1 by simpa [by'] using hz 3)
  intro i
  fin_cases i
  · exact hyp.1
  · exact hyp.2
  · exact ex.symm ▸ hyp.1
  · exact ey.symm ▸ hyp.2

private theorem units (T : Triangle) {p : ℕ} (hp : p.Prime) (ph : p ∣ T.h) :
    ¬ (p:ℤ) ∣ T.a ∧ ¬ (p:ℤ) ∣ T.b := by
  have dh : (p:ℤ) ∣ (T.h:ℤ)^2 := dvd_pow (by exact_mod_cast ph) (by decide : 2 ≠ 0)
  rw [← T.circle] at dh
  have pi := Nat.prime_iff_prime_int.mp hp
  exact ⟨fun ha => T.primitive p hp ⟨ha,pi.dvd_of_dvd_pow ((dvd_add_right (dvd_pow ha (by decide : 2 ≠ 0))).mp dh)⟩,
    fun hb => T.primitive p hp ⟨pi.dvd_of_dvd_pow ((dvd_add_left (dvd_pow hb (by decide : 2 ≠ 0))).mp dh),hb⟩⟩

private theorem den_eq (m : ℤ) {n : ℕ} (hn : 0 < n) :
    ((m:ℚ)/n).den=n/n.gcd m.natAbs := by
  rw [show (m:ℚ)/n=Rat.divInt m (n:ℤ) by simp [Rat.divInt_eq_div]]
  rw [Rat.divInt_ofNat,Rat.den_mkRat,if_neg hn.ne']

theorem pair_den (T S : Triangle) :
    (((T.a*S.a:ℤ):ℚ)/(T.h*S.h:ℕ)).den.lcm
      (((T.b*S.b:ℤ):ℚ)/(T.h*S.h:ℕ)).den = T.h*S.h := by
  let n := T.h*S.h
  have hn : 0 < n := Nat.mul_pos T.pos S.pos
  have cop : Nat.Coprime (n.gcd (T.a*S.a).natAbs) (n.gcd (T.b*S.b).natAbs) := by
    apply Nat.coprime_of_dvd'
    intro p hp hx hy
    have ph : p ∣ n := hx.trans (Nat.gcd_dvd_left _ _)
    have px := Int.natCast_dvd.mpr (hx.trans (Nat.gcd_dvd_right _ _))
    have py := Int.natCast_dvd.mpr (hy.trans (Nat.gcd_dvd_right _ _))
    have pi := Nat.prime_iff_prime_int.mp hp
    rcases hp.dvd_mul.mp ph with hl | hr
    · obtain ⟨ua,ub⟩ := units T hp hl
      exact False.elim (S.primitive p hp ⟨(pi.dvd_mul.mp px).resolve_left ua,(pi.dvd_mul.mp py).resolve_left ub⟩)
    · obtain ⟨ua,ub⟩ := units S hp hr
      exact False.elim (T.primitive p hp ⟨(pi.dvd_mul.mp px).resolve_right ua,(pi.dvd_mul.mp py).resolve_right ub⟩)
  rw [den_eq _ hn,den_eq _ hn,Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _),cop.gcd_eq_one,Nat.div_one]

theorem center_product {e : ℕ} {a b : ℤ} (he : 0 < e) (prim : Primitive (grid ((e:ℤ)^2) a b))
    (realizes : Realization (normalizedCorner e a) (normalizedCorner e b)) :
    ∃ T S : Triangle, e^2=T.h*S.h ∧ a=T.a*S.a ∧ b=T.b*S.b := by
  obtain ⟨x,y,z,w,c1,c2,hx,hy⟩ := realizes
  obtain ⟨T,tx,ty⟩ := lift_circle c1
  obtain ⟨S,sz,sw⟩ := lift_circle c2
  have quot (l k : ℤ) (i j : ℚ) (el : (l:ℚ)=T.h*i) (ek : (k:ℚ)=S.h*j) :
      i*j=(((l*k:ℤ):ℚ)/(T.h*S.h:ℕ)) := by
    have h : ((T.h*S.h:ℕ):ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos T.pos S.pos).ne'
    apply (eq_div_iff h).mpr
    push_cast; rw [el,ek]; ring
  have aeq := hx.trans (quot _ _ _ _ tx sz)
  have beq := hy.trans (quot _ _ _ _ ty sw)
  have hh := center_sq_eq_lcm_den he prim
  rw [aeq,beq,pair_den] at hh
  have cancel (t l : ℤ) (eq : normalizedCorner e t = (l:ℚ)/(T.h*S.h:ℕ)) : t=l := by
    change (t:ℚ)/(e:ℚ)^2=_ at eq
    rw [← hh,Nat.cast_pow] at eq
    exact_mod_cast (div_left_inj' (show (e:ℚ)^2 ≠ 0 by positivity)).mp eq
  exact ⟨T,S,hh,cancel _ _ aeq,cancel _ _ beq⟩

theorem full_grid_triangles {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ∃ T S : Triangle, e^2=T.h*S.h ∧ a=T.a*S.a ∧ b=T.b*S.b :=
  center_product he prim (box_realizes (MagicSquareCorner.box_of_grid he sq))

#print axioms full_grid_triangles

/-- At a center prime, a vanishing edge offset detects a common
hypotenuse prime, independently of any square tests. -/
theorem common_iff_edge (T S : Triangle) {p : ℕ} (hp : p.Prime) (ph : p ∣ T.h*S.h) :
    (p ∣ T.h ∧ p ∣ S.h) ↔
      ((p:ℤ) ∣ T.a*S.a+T.b*S.b ∨ (p:ℤ) ∣ T.a*S.a-T.b*S.b) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := T.a
  let B : ZMod p := T.b
  let C : ZMod p := S.a
  let D : ZMod p := S.b
  have t : A^2+B^2=(T.h:ZMod p)^2 := by simpa [A,B] using congrArg (fun i : ℤ => (i:ZMod p)) T.circle
  have s : C^2+D^2=(S.h:ZMod p)^2 := by simpa [C,D] using congrArg (fun i : ℤ => (i:ZMod p)) S.circle
  have id : (A*C+B*D)*(A*C-B*D)=A^2*(S.h:ZMod p)^2-D^2*(T.h:ZMod p)^2 := by
    linear_combination A^2*s-D^2*t
  have eq : ((p:ℤ) ∣ T.a*S.a+T.b*S.b ∨ (p:ℤ) ∣ T.a*S.a-T.b*S.b) ↔
      (A*C+B*D)*(A*C-B*D)=0 := by
    rw [mul_eq_zero]
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_sub,Int.cast_mul,A,B,C,D]
  rw [eq,id]
  constructor
  · rintro ⟨h,k⟩
    simp [(ZMod.natCast_eq_zero_iff ..).mpr h,(ZMod.natCast_eq_zero_iff ..).mpr k]
  · intro z
    rcases hp.dvd_mul.mp ph with h | k
    · have ha : A ≠ 0 := fun h0 => (units T hp h).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h0)
      rw [(ZMod.natCast_eq_zero_iff ..).mpr h] at z
      simpa [ha,ZMod.natCast_eq_zero_iff] using (show p ∣ T.h ∧ (A^2*(S.h:ZMod p)^2=0) from ⟨h,by simpa using z⟩)
    · have hd : D ≠ 0 := fun h0 => (units S hp k).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h0)
      rw [(ZMod.natCast_eq_zero_iff ..).mpr k] at z
      simpa [hd,ZMod.natCast_eq_zero_iff] using (show (D^2*(T.h:ZMod p)^2=0) ∧ p ∣ S.h from ⟨by simpa using z,k⟩)

theorem common_prime_mod_eight (T S : Triangle) {p e : ℕ} (hp : p.Prime)
    (ht : p ∣ T.h) (hs : p ∣ S.h) (eq : e^2=T.h*S.h)
    (prim : Primitive (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b)))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) : p%8=1 := by
  have ph : p ∣ T.h*S.h := dvd_mul_of_dvd_left ht _
  have pe := hp.dvd_of_dvd_pow (eq ▸ ph : p ∣ e^2)
  exact primitive_center_edge_prime_mod_eight hp pe prim sq ((common_iff_edge T S hp ph).mp ⟨ht,hs⟩)

/-- Euclid parameters with the even leg in opposite positions make all
four integral edge entries squares for every pair of parameters. -/
theorem four_edge_roots (m n r s : ℤ) :
    let h := (m^2+n^2)*(r^2+s^2)
    let u := (m^2-n^2)*(2*r*s)
    let v := (2*m*n)*(r^2-s^2)
    let j := m*r-n*s
    let k := m*s+n*r
    let l := m*r+n*s
    let q := m*s-n*r
    h+u+v=(j+k)^2 ∧ h-u-v=(j-k)^2 ∧
    h+u-v=(l+q)^2 ∧ h-u+v=(l-q)^2 := by
  dsimp
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

#print axioms four_edge_roots

#print axioms lift_circle
#print axioms pair_den
#print axioms center_product
#print axioms common_iff_edge
#print axioms common_prime_mod_eight
end MagicSquareCircleHeight
