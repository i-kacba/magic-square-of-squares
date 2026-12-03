import MagicSquareResearch.ThreePrimeSharedCornerBalancedCore
import MagicSquareResearch.ThreePrimeDoubleInterior

/-! Signed layout and split-component comparisons for a retained balanced index. -/
namespace ThreePrimeResidual.SharedCornerBalanced
open MagicSquareCenter
open EFEExceptional
open SharedEdge (Skew)

abbrev Fits (W : G) (x y : ℤ) (i : Fin 4) := |offset W|=|directions x y i|

private def weight (t i : Fin 4) : ℤ := if 2 ≤ t.val ∧ 2 ≤ i.val then 2 else 1

private def correction (t i : Fin 4) : ℤ :=
  if (t=0 ∧ i=3) ∨ (t=2 ∧ i=1) then -1 else 1

private theorem residue_dir {A : Type*} [CommRing A] {x y : ℤ} {t i : Fin 4} (ne : i≠t)
    (z : (directions x y t:A)=0) :
    (directions x y i:A) = (correction t i:A)*(weight t i:A)*
      (if t=0 then (y:A) else (x:A)) := by
  fin_cases t
  · have X : (x:A)=0 := by simpa [directions] using z
    fin_cases i <;> try exact (ne rfl).elim
    all_goals simp [directions,correction,weight,X]
  · have Y : (y:A)=0 := by simpa [directions] using z
    fin_cases i <;> try exact (ne rfl).elim
    all_goals simp [directions,correction,weight,Y]
  · have H : (x:A)+(y:A)=0 := by simpa [directions] using z
    have Y : (y:A)=-(x:A) := by linear_combination H
    fin_cases i <;> try exact (ne rfl).elim
    all_goals simp [directions,correction,weight,Y] <;> ring
  · have H : (x:A)-(y:A)=0 := by simpa [directions] using z
    have Y : (y:A)=(x:A) := by linear_combination -H
    fin_cases i <;> try exact (ne rfl).elim
    all_goals simp [directions,correction,weight,Y] <;> ring

private theorem signed_projection {W : G} {x y : ℤ} {t i : Fin 4}
    (fit : Fits W x y i) (ne : i≠t) :
    ∃ d : ℤ, (d=1 ∨ d= -1) ∧ ∀ (m : ℕ), ((m:ℤ) ∣ directions x y t) →
      (offset W:ZMod m)=(d:ZMod m)*(weight t i:ZMod m)*
        (if t=0 then (y:ZMod m) else (x:ZMod m)) := by
  have H : ∃ k : ℤ, (k=1 ∨ k= -1) ∧ offset W=k*directions x y i := by
    rcases abs_eq_abs.mp fit with e | e
    · exact ⟨1,Or.inl rfl,by simpa using e⟩
    · exact ⟨-1,Or.inr rfl,by simpa using e⟩
  obtain ⟨k,K,E⟩ := H
  have C : correction t i=1 ∨ correction t i= -1 := by unfold correction; split <;> simp
  refine ⟨k*correction t i,?_,fun m D => ?_⟩
  · rcases K with h | h <;> rcases C with j | j <;> norm_num [h,j]
  · rw [E,Int.cast_mul,residue_dir ne ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D),Int.cast_mul]
    ring

/-- The two comparison signs are chosen before reduction, so their product
works unchanged at both of the depth-two prime squares. -/
theorem signed_pair {W V : G} {x y : ℤ} {t i j : Fin 4}
    (fi : Fits W x y i) (fj : Fits V x y j) (it : i≠t) (jt : j≠t) :
    ∃ d : ℤ, (d=1 ∨ d= -1) ∧ ∀ (m : ℕ), ((m:ℤ)∣directions x y t) →
      (weight t j:ZMod m)*(offset W:ZMod m)=
        (d:ZMod m)*(weight t i:ZMod m)*(offset V:ZMod m) := by
  obtain ⟨s,S,E⟩ := signed_projection fi it
  obtain ⟨u,U,F⟩ := signed_projection fj jt
  refine ⟨s*u,?_,fun m D => ?_⟩
  · rcases S with h | h <;> rcases U with k | k <;> norm_num [h,k]
  · rw [E m D,F m D]
    rcases U with h | h <;> rw [h] <;> push_cast <;> ring

private theorem corner_relation {m : ℕ} {W V : G} {x y : ℤ} {t i j : Fin 4}
    (corner : t.val<2) (d : (m:ℤ)∣directions x y t)
    (fi : Fits W x y i) (fj : Fits V x y j) (it : i≠t) (jt : j≠t) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧ (offset W:ZMod m)=(e:ZMod m)*(offset V:ZMod m) := by
  obtain ⟨e,S,H⟩ := signed_pair fi fj it jt
  exact ⟨e,S,by simpa [weight,not_le.mpr corner] using H m d⟩

private theorem killed_power {p : ℕ} {P : G} (C : Component p (star P)) {n : ℕ} (hn : 0<n) :
    C.f (star (P^n))^2=0 := by
  rw [star_pow,map_pow,←pow_mul,Nat.mul_comm n,pow_mul,C.kill,zero_pow hn.ne']

private theorem live_power {p : ℕ} {P : G} (C : Component p (star P)) (n : ℕ) :
    IsUnit (C.f (P^n)) := by
  have U : IsUnit (C.f P) := by simpa only [star_star] using C.other
  simpa only [map_pow] using U.pow n

private theorem common_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    {P Q : G} (NQ : normZ Q=q) (C : Component p (star P)) :
    IsUnit (C.f (P^4*Q^4)) ∧ C.f (star (P^4*Q^4))^2=0 := by
  constructor
  · rw [map_mul,map_pow C.f Q]
    exact (live_power C 4).mul ((norm_units hp hq pq NQ C.f).1.pow 4)
  · rw [star_mul,map_mul,mul_pow,killed_power C (by decide),mul_zero]

/-- At the shared interior corner a balanced retained word can be compared
with any matching pair of extreme depth-two sides. -/
theorem balanced_comparison {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (po : p%2=1) (ro : r%2=1) {P Q R : G}
    (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r) {x y : ℤ} {s t u : Fin 4}
    (corner : s.val<2) (ts : t≠s) (us : u≠s) (dp : (↑(p^2):ℤ)∣directions x y s)
    (Fu : Fits ((P^4*Q^4)*R^2) x y u) (Ft : Fits ((P^4*Q^4)*((r:ℤ):G)) x y t) :
    (p:ℤ)^4≤2*(r:ℤ) := by
  obtain ⟨e,S,E⟩ := corner_relation corner dp Fu Ft us ts
  obtain ⟨C⟩ := component hp po ((normZ_star P).trans NP)
  obtain ⟨A,B⟩ := common_unit hp hq pq NQ C
  have D := projection_reduce C.f A B (c:=1) (d:=e) (by simpa using E)
  apply balanced_height hp hr pr po ro NR C.f
  rcases S with h | h
  · exact Or.inl (by simpa [h,map_intCast,←map_pow,←pow_mul] using D)
  · exact Or.inr (by simpa [h,map_intCast,←map_pow,←pow_mul] using D)

private theorem paired_weights :
    ∀ s t u v : Fin 4, s.val<2 → 2 ≤ t.val → u≠s → v≠s → u≠t → v≠t → u≠v →
      (weight t u=1 ∧ weight t v=2) ∨ (weight t u=2 ∧ weight t v=1) := by
  unfold weight
  decide +kernel

/-- Reducing at the balanced simple prime uses coefficient one at a corner,
and one versus two at an edge. The removed shared corner is excluded from
the two compared columns. -/
theorem balanced_modulus {r : ℕ} (hr : r.Prime) (ro : r%2=1) {R Z H : G}
    (NR : normZ R=r) (hu : ∀ f : G →+* ZMod (r^2), IsUnit (f H)) {x y : ℤ}
    {s t u v : Fin 4} (sc : s.val<2) (us : u≠s) (vs : v≠s)
    (ut : u≠t) (vt : v≠t) (uv : u≠v) (dr : (↑(r^2):ℤ)∣directions x y t)
    (Fu : Fits ((R^2*H)*Z^4) x y u) (Fv : Fits ((R^2*H)*(star Z)^4) x y v) :
    ∃ f : G →+* ZMod (r^2), if t.val<2 then PM (f (Z^8)) (f (star (Z^8))) else Skew f Z := by
  obtain ⟨d,S,E⟩ := signed_pair Fu Fv ut vt
  obtain ⟨C⟩ := component hr ro ((normZ_star R).trans NR)
  have A : IsUnit (C.f (R^2*H)) := by rw [map_mul]; exact (live_power C 2).mul (hu C.f)
  have B : C.f (star (R^2*H))^2=0 := by
    rw [star_mul,map_mul,mul_pow,killed_power C (by decide),mul_zero]
  have D := projection_reduce C.f A B (c:=weight t v) (d:=d*weight t u)
    (by simpa only [Int.cast_mul] using E _ dr)
  have F : (weight t v : ZMod (r^2))*C.f (Z^8) =
      (d:ZMod (r^2))*(weight t u:ZMod (r^2))*C.f (star (Z^8)) := by
    simpa only [←map_pow,←pow_mul,star_pow,Nat.reduceMul,Int.cast_mul] using D
  refine ⟨C.f,?_⟩
  by_cases tc : t.val<2
  · rw [if_pos tc]
    rcases S with h | h
    · exact Or.inl (by simpa [weight,not_le.mpr tc,h] using F)
    · exact Or.inr (by simpa [weight,not_le.mpr tc,h] using F)
  · rw [if_neg tc]
    rcases paired_weights s t u v sc (by omega) us vs ut vt uv with ⟨a,b⟩ | ⟨a,b⟩
    · right
      rcases S with h | h
      · exact Or.inl (by simpa [a,b,h] using F.symm)
      · have K : 2*C.f (Z^8)= -(C.f (star (Z^8))) := by simpa [a,b,h] using F
        exact Or.inr (by linear_combination K)
    · left
      rcases S with h | h
      · exact Or.inl (by simpa [a,b,h] using F)
      · exact Or.inr (by simpa [a,b,h] using F)

private theorem compare_signs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (po : p%2=1) {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) {d : ℤ}
    (eq : (offset ((P^4*Q^4)*R^2):ZMod (p^2))=
      (d:ZMod (p^2))*(offset ((P^4*Q^4)*(star R)^2):ZMod (p^2))) :
    ∃ f : G →+* ZMod (p^2), f (R^4)=(d:ZMod (p^2))*f (star (R^4)) := by
  obtain ⟨C⟩ := component hp po ((normZ_star P).trans NP)
  obtain ⟨A,B⟩ := common_unit hp hq pq NQ C
  have D := projection_reduce C.f A B (c:=1) (d:=d) (by simpa using eq)
  exact ⟨C.f,by simpa only [Int.cast_one,one_mul,←map_pow,←pow_mul,star_pow,Nat.reduceMul] using D⟩

/-- The two depth-two primes divide the same coordinate, because the sign
is inherited from the integer pair before either reduction. -/
theorem joint_coordinate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (po : p%2=1) (qo : q%2=1) {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q)
    {x y : ℤ} {s u v : Fin 4} (sc : s.val<2) (us : u≠s) (vs : v≠s)
    (dp : (↑(p^2):ℤ)∣directions x y s) (dq : (↑(q^2):ℤ)∣directions x y s)
    (Fu : Fits ((P^4*Q^4)*R^2) x y u) (Fv : Fits ((P^4*Q^4)*(star R)^2) x y v) :
    (↑((p*q)^2):ℤ)∣(R^4).re ∨ (↑((p*q)^2):ℤ)∣(R^4).im := by
  obtain ⟨d,S,H⟩ := signed_pair Fu Fv us vs
  have E (m : ℕ) (D : (m:ℤ)∣directions x y s) :
      (offset ((P^4*Q^4)*R^2):ZMod m)=
        (d:ZMod m)*(offset ((P^4*Q^4)*(star R)^2):ZMod m) := by
    simpa [weight,not_le.mpr sc] using H m D
  obtain ⟨f,F⟩ := compare_signs hp hq pq po NP NQ (E (p^2) dp)
  obtain ⟨g,G'⟩ := compare_signs hq hp pq.symm qo NQ NP
    (by simpa only [mul_comm (Q^4) (P^4)] using E (q^2) dq)
  rcases S with h | h
  · right
    exact joint_square_dvd hp hq pq (imag_dvd_of_eq hp po f (by simpa [h] using F))
      (imag_dvd_of_eq hq qo g (by simpa [h] using G'))
  · left
    exact joint_square_dvd hp hq pq (real_dvd_of_neg hp po f (by simpa [h] using F))
      (real_dvd_of_neg hq qo g (by simpa [h] using G'))

#print axioms signed_pair
#print axioms balanced_comparison
#print axioms balanced_modulus
#print axioms joint_coordinate
end ThreePrimeResidual.SharedCornerBalanced

