import MagicSquareResearch.ThreePrimeBinaryNamed
import MagicSquareResearch.ThreePrimeBinaryMidpoint

/-! A single phase-midpoint exclusion covers nine different physical masks. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

def pick (z : G) (d : Digit) : G := ![star z,1,z] d
def grouped (A : Fin 3 → G) (v : Vector) : G := pick (A 0) (v 0)*pick (A 1) (v 1)*pick (A 2) (v 2)

theorem grouped_properties {A : Fin 3 → G} (B : Blocks A) (v : Vector) (used : ∃ i, v i≠1) :
    EFEComposite.Primitive (grouped A v) ∧ Odd (normZ (grouped A v)) ∧ 1<normZ (grouped A v) := by
  have E (z : G) (d : Digit) : pick z d=(side (decide (d=2)) z)^(if d=1 then 0 else 1 : ℕ) := by
    fin_cases d <;> simp [pick,side]
  have N i : normZ (pick (A i) (v i))=if v i=1 then 1 else normZ (A i) := by
    rw [E,normZ_pow,side_norm]; split <;> simp
  have O i : Odd (normZ (pick (A i) (v i))) := by rw [N]; split <;> first | decide | exact B.odd i
  have L i : 1≤normZ (pick (A i) (v i)) := by rw [N]; split <;> have := B.big i <;> omega
  have P i : v i≠1 → 1<normZ (pick (A i) (v i)) := by intro h; rw [N,if_neg h]; exact B.big i
  refine ⟨?_,?_,?_⟩
  · simpa only [grouped,E] using primitive_product B (fun i => decide (v i=2)) (fun i => if v i=1 then 0 else 1)
  · simpa only [grouped,normZ_mul] using ((O 0).mul (O 1)).mul (O 2)
  · obtain ⟨i,hi⟩ := used
    have H := P i hi
    rw [grouped,normZ_mul,normZ_mul]
    let t (j : Fin 3) := normZ (pick (A j) (v j))
    change 1<t 0*t 1*t 2
    change 1<t i at H
    have p0 : 0≤t 0 := (by have := L 0; change 1≤t 0 at this; omega)
    have p1 : 0≤t 1 := (by have := L 1; change 1≤t 1 at this; omega)
    have p2 : 0≤t 2 := (by have := L 2; change 1≤t 2 at this; omega)
    have a0 : t 0≤t 0*t 1 := by simpa using mul_le_mul_of_nonneg_left (L 1) p0
    have a1 : t 1≤t 0*t 1 := by simpa using mul_le_mul_of_nonneg_right (L 0) p1
    have a2 : t 0*t 1≤t 0*t 1*t 2 := by simpa using mul_le_mul_of_nonneg_left (L 2) (mul_nonneg p0 p1)
    have a3 : t 2≤t 0*t 1*t 2 := by
      have hh : 1≤t 0*t 1 := (L 0).trans a0
      simpa using mul_le_mul_of_nonneg_right hh p2
    fin_cases i
    · exact lt_of_lt_of_le H (a0.trans a2)
    · exact lt_of_lt_of_le H (a1.trans a2)
    · exact lt_of_lt_of_le H a3

def rev (b : Bool) (v : Vector) : Vector := fun i => if b then complement (v i) else v i
def combine (u v : Vector) : Vector := fun i => if u i=1 then v i else u i

theorem products (A : Fin 3 → G) {u v : Vector} (parted : ∀ i, (u i=1) ↔ (v i≠1)) :
    value A u=(grouped A u)^2*(normZ (grouped A v):G) ∧
    value A (combine u v)=(grouped A u*grouped A v)^2 ∧
    value A (combine u (rev true v))=(grouped A u*star (grouped A v))^2 := by
  have row (z : G) (a b : Digit) (H : (a=1)↔(b≠1)) :
      part z a=(pick z a)^2*(pick z b*star (pick z b)) ∧
      part z (if a=1 then b else a)=(pick z a*pick z b)^2 ∧
      part z (if a=1 then complement b else a)=(pick z a*star (pick z b))^2 := by
    fin_cases a <;> fin_cases b <;> simp_all [part,pick,complement,mul_comm]
  have r i := row (A i) (u i) (v i) (parted i)
  rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  dsimp only [value,combine,rev,grouped,if_true]
  constructor
  · rw [(r 0).1,(r 1).1,(r 2).1]
    simp only [star_mul]; ring
  constructor
  · rw [(r 0).2.1,(r 1).2.1,(r 2).2.1]; ring
  · simp only [↓reduceIte]
    rw [(r 0).2.2,(r 1).2.2,(r 2).2.2]
    simp only [star_mul]; ring

theorem rev_abs (A : Fin 3 → G) (v : Vector) (b : Bool) :
    |offset (value A (rev b v))|=|offset (value A v)| := by
  cases b
  · rfl
  · change |offset (value A (fun i => complement (v i)))|=_
    rw [flip_value]
    simp [offset,←star_pow,Zsqrtd.im_star]

def midpointNames : List (Fin 28) := [0,1,2,6,7,8,10,11,12]

structure Frame where
  mid : Fin 4
  plus : Fin 4
  minus : Fin 4
  flipPlus : Bool
  flipMinus : Bool

private def frame (n : Fin 28) : Frame :=
  match n.val with
  | 0 => ⟨0,2,3,false,true⟩
  | 1 => ⟨2,0,1,false,true⟩
  | 2 => ⟨0,1,3,false,true⟩
  | 6 => ⟨0,1,2,false,false⟩
  | 7 => ⟨2,0,1,false,false⟩
  | 8 => ⟨0,2,3,false,false⟩
  | 10 => ⟨0,2,3,false,false⟩
  | 11 => ⟨0,1,3,false,false⟩
  | _ => ⟨2,0,1,false,false⟩

private def stepV (n : Fin 28) : Vector := fun i =>
  if namedDigit n (frame n).mid i=1 then rev (frame n).flipPlus (namedDigit n (frame n).plus) i else 1

set_option maxHeartbeats 0 in
private theorem frames : ∀ n : Fin 28, n ∈ midpointNames →
    let f := frame n
    let u := namedDigit n f.mid
    let v := stepV n
    (∀ i, u i=1 ↔ v i≠1) ∧ (∃ i, u i≠1) ∧ (∃ i, v i≠1) ∧
    rev f.flipPlus (namedDigit n f.plus)=combine u v ∧
    rev f.flipMinus (namedDigit n f.minus)=combine u (rev true v) ∧
    f.mid≠f.plus ∧ f.mid≠f.minus ∧ f.plus≠f.minus ∧
      ((2≤f.plus.val ∧ 2≤f.minus.val) ∨ (f.mid.val<2 ∧ f.plus.val<2) ∨
       (f.mid.val<2 ∧ f.minus.val<2) ∨ (f.plus.val<2 ∧ f.minus.val<2)) := by decide +kernel

private theorem layout_relation {i j k : Fin 4} (di : i≠j) (dk : i≠k) (dj : j≠k)
    (roles : (2≤j.val ∧ 2≤k.val) ∨ (i.val<2 ∧ j.val<2) ∨
       (i.val<2 ∧ k.val<2) ∨ (j.val<2 ∧ k.val<2))
    {x y a b c : ℤ} (A : |a|=|directions x y i|) (B : |b|=|directions x y j|)
    (C : |c|=|directions x y k|) :
    ∃ m : ℤ, (m=1 ∨ m=2) ∧ MidRelation m a b c := by
  let m : ℤ := if 2≤j.val ∧ 2≤k.val then 2 else 1
  refine ⟨m,by dsimp [m]; split <;> simp,?_⟩
  have raw : MidRelation m (directions x y i) (directions x y j) (directions x y k) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all only [Fin.isValue,ne_eq,not_true_eq_false,or_self] <;>
      simp_all [m,directions,MidRelation,PM] <;> omega
  rcases abs_eq_abs.mp A with ha|ha <;> rcases abs_eq_abs.mp B with hb|hb <;> rcases abs_eq_abs.mp C with hc|hc <;>
    rw [ha,hb,hc] <;> unfold MidRelation PM at * <;> (try simp only [mul_neg]) <;> omega

/-- Uniform in the order and exponents of the three blocks. -/
theorem nine_excluded (n : Fin 28) (member : n∈midpointNames) {A : Fin 3 → G} (B : Blocks A)
    (layout : let w := namedWord n A; Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) :
    False := by
  obtain ⟨x,y,h0,h1,h2,h3⟩ := layout
  have S (j : Fin 4) : |offset (namedWord n A j)|=|directions x y j| := by
    fin_cases j
    · exact (abs_eq_abs.mpr h0).symm
    · exact (abs_eq_abs.mpr h1).symm
    · exact abs_eq_abs.mpr h2
    · exact abs_eq_abs.mpr h3
  let f := frame n
  let u := namedDigit n f.mid
  let v := stepV n
  obtain ⟨partition,actU,actV,P,Q,ij,ik,jk,roles⟩ := frames n member
  obtain ⟨pu,ou,bu⟩ := grouped_properties B u actU
  obtain ⟨pv,ov,bv⟩ := grouped_properties B v actV
  obtain ⟨base,plus,minus⟩ := products A partition
  have mid := S f.mid
  change |offset (value A u)|=_ at mid
  rw [base] at mid
  have ep := (rev_abs A (namedDigit n f.plus) f.flipPlus).trans (S f.plus)
  have em := (rev_abs A (namedDigit n f.minus) f.flipMinus).trans (S f.minus)
  rw [P,plus] at ep
  rw [Q,minus] at em
  obtain ⟨m,hm,rel⟩ := layout_relation ij ik jk roles mid ep em
  exact midpoint_excluded pu pv ou ov bu bv hm rel

#print axioms nine_excluded
end ThreePrimeResidual.Physical.Binary
