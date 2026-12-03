import MagicSquareResearch.ThreePrimeSharedCornerBalancedFinish
import MagicSquareResearch.ThreePrimeSharedEdgeBridge

/-! The two signed equations after removing a retained balanced column. -/
namespace ThreePrimeResidual.SharedEdge.Balanced
open MagicSquareCenter
open SharedCornerBalanced (Fits projection_reduce)

def weight (t j : Fin 4) : ℤ := if 2 ≤ t.val ∧ 2 ≤ j.val then 2 else 1

private def correction (t j : Fin 4) : ℤ :=
  if (t=0 ∧ j=3) ∨ (t=2 ∧ j=1) then -1 else 1

abbrev Sign (e : ℤ) : Prop := e=1 ∨ e= -1

theorem sign_mul {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  rcases ha with h|h <;> rcases hb with k|k <;> norm_num [Sign,h,k]

private theorem direction_mod {A : Type*} [CommRing A] {x y : ℤ} {t j : Fin 4}
    (ne : j≠t) (zero : (directions x y t:A)=0) :
    (directions x y j:A)=(correction t j:A)*(weight t j:A)*
      (if t=0 then (y:A) else (x:A)) := by
  fin_cases t
  · have X : (x:A)=0 := by simpa [directions] using zero
    fin_cases j <;> try exact (ne rfl).elim
    all_goals simp [directions,correction,weight,X]
  · have Y : (y:A)=0 := by simpa [directions] using zero
    fin_cases j <;> try exact (ne rfl).elim
    all_goals simp [directions,correction,weight,Y]
  · have H : (x:A)+(y:A)=0 := by simpa [directions] using zero
    have Y : (y:A)=-(x:A) := by linear_combination H
    fin_cases j <;> try exact (ne rfl).elim
    all_goals simp [directions,correction,weight,Y] <;> ring
  · have H : (x:A)-(y:A)=0 := by simpa [directions] using zero
    have Y : (y:A)=(x:A) := by linear_combination -H
    fin_cases j <;> try exact (ne rfl).elim
    all_goals simp [directions,correction,weight,Y] <;> ring

private theorem signed_word {W : G} {x y : ℤ} {t j : Fin 4}
    (fit : Fits W x y j) (ne : j≠t) :
    ∃ e : ℤ, Sign e ∧ ∀ (m : ℕ), ((m:ℤ) ∣ directions x y t) →
      (offset W:ZMod m)=(e:ZMod m)*(weight t j:ZMod m)*
        (if t=0 then (y:ZMod m) else (x:ZMod m)) := by
  have H : ∃ k : ℤ, Sign k ∧ offset W=k*directions x y j := by
    rcases abs_eq_abs.mp fit with e|e
    · exact ⟨1,Or.inl rfl,by simpa using e⟩
    · exact ⟨-1,Or.inr rfl,by simp [e]⟩
  obtain ⟨k,K,E⟩ := H
  have C : Sign (correction t j) := by unfold correction; split <;> simp [Sign]
  refine ⟨k*correction t j,sign_mul K C,fun m D => ?_⟩
  rw [E,Int.cast_mul,direction_mod ne ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D),Int.cast_mul]
  ring

private theorem cross {m : ℕ} {a b z : ZMod m} {c d e g : ℤ}
    (G' : Sign g) (A : a=(e:ZMod m)*(c:ZMod m)*z)
    (B : b=(g:ZMod m)*(d:ZMod m)*z) :
    (d:ZMod m)*a=((e*g:ℤ):ZMod m)*(c:ZMod m)*b := by
  rw [A,B,Int.cast_mul]
  rcases G' with h|h <;> rw [h] <;> push_cast <;> ring

/-- Both equations are obtained from the same three integer signs. -/
theorem signed_pairs {W U V : G} {x y : ℤ} {t s u v : Fin 4}
    (Fs : Fits W x y s) (Fu : Fits U x y u) (Fv : Fits V x y v)
    (st : s≠t) (ut : u≠t) (vt : v≠t) :
    ∃ es eu ev : ℤ, Sign es ∧ Sign eu ∧ Sign ev ∧
      ∀ (m : ℕ), ((m:ℤ)∣directions x y t) →
        (weight t u:ZMod m)*(offset W:ZMod m)=
          ((es*eu*weight t s:ℤ):ZMod m)*(offset U:ZMod m) ∧
        (weight t u:ZMod m)*(offset V:ZMod m)=
          ((ev*eu*weight t v:ℤ):ZMod m)*(offset U:ZMod m) := by
  obtain ⟨es,S,E⟩ := signed_word Fs st
  obtain ⟨eu,U',F⟩ := signed_word Fu ut
  obtain ⟨ev,V',J⟩ := signed_word Fv vt
  exact ⟨es,eu,ev,S,U',V',fun m h=>⟨
    by simpa only [Int.cast_mul] using cross U' (E m h) (F m h),
    by simpa only [Int.cast_mul] using cross U' (J m h) (F m h)⟩⟩

theorem signed_pair {W U : G} {x y : ℤ} {t s u : Fin 4}
    (Fs : Fits W x y s) (Fu : Fits U x y u) (st : s≠t) (ut : u≠t) :
    ∃ e : ℤ, Sign e ∧ ∀ m : ℕ, ((m:ℤ)∣directions x y t) →
      (weight t u:ZMod m)*(offset W:ZMod m)=
        ((e*weight t s:ℤ):ZMod m)*(offset U:ZMod m) := by
  obtain ⟨e,g,_,E,G',_,K⟩ := signed_pairs Fs Fu Fu st ut ut
  exact ⟨e*g,sign_mul E G',fun m h => (K m h).1⟩

theorem component_power {p : ℕ} {P : G} (C : Component p (star P)) (n : ℕ) (hn : 0<n) :
    IsUnit (C.f (P^n)) ∧ C.f (star (P^n))^2=0 := by
  constructor
  · have H : IsUnit (C.f P) := by simpa only [star_star] using C.other
    simpa only [map_pow] using H.pow n
  · rw [star_pow,map_pow,←pow_mul,Nat.mul_comm n,pow_mul,C.kill,zero_pow hn.ne']

/-- The projections at the simple-prime square keep the same reference sign. -/
theorem r_projections {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {R W U V : G} (NR : normZ R=r) {x y : ℤ} {t s u v : Fin 4}
    (dr : (↑(r^2):ℤ)∣directions x y t)
    (Fs : Fits (R^2*W) x y s) (Fu : Fits (R^2*U) x y u) (Fv : Fits (R^2*V) x y v)
    (st : s≠t) (ut : u≠t) (vt : v≠t) :
    ∃ (f : G →+* ZMod (r^2)) (es eu ev : ℤ), Sign es ∧ Sign eu ∧ Sign ev ∧
      (weight t u:ZMod (r^2))*f W^2=((es*eu*weight t s:ℤ):ZMod (r^2))*f U^2 ∧
      (weight t u:ZMod (r^2))*f V^2=((ev*eu*weight t v:ℤ):ZMod (r^2))*f U^2 := by
  obtain ⟨es,eu,ev,S,E,V',H⟩ := signed_pairs Fs Fu Fv st ut vt
  obtain ⟨C⟩ := component hr ro ((normZ_star R).trans NR)
  obtain ⟨A,B⟩ := component_power C 2 (by decide)
  exact ⟨C.f,es,eu,ev,S,E,V',projection_reduce C.f A B (H _ dr).1,
    projection_reduce C.f A B (H _ dr).2⟩

theorem common_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    {P Q : G} (NQ : normZ Q=q) (C : Component p (star P)) :
    IsUnit (C.f (P^4*Q^4)) ∧ C.f (star (P^4*Q^4))^2=0 := by
  obtain ⟨a,b⟩ := component_power C 4 (by decide)
  constructor
  · rw [map_mul,map_pow C.f Q]
    exact a.mul ((norm_units hp hq pq NQ C.f).1.pow 4)
  · rw [star_mul,map_mul,mul_pow,b,mul_zero]

/-- At the shared edge, alignment at both depth-two rows leaves only (R)
in the exact weighted comparison. -/
theorem depth_compare {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (po : p%2=1)
    {P Q Z W : G} (NP : normZ P=p) (NQ : normZ Q=q)
    {c d : ℤ}
    (E : (c:ZMod (p^2))*(offset ((P^4*Q^4)*Z):ZMod (p^2))=
      (d:ZMod (p^2))*(offset ((P^4*Q^4)*W):ZMod (p^2))) :
    ∃ f : G →+* ZMod (p^2), (c:ZMod (p^2))*f Z^2=(d:ZMod (p^2))*f W^2 := by
  obtain ⟨C⟩ := component hp po ((normZ_star P).trans NP)
  obtain ⟨A,B⟩ := common_power hp hq pq NQ C
  exact ⟨C.f,projection_reduce C.f A B E⟩

theorem pm_of_coeff {A : Type*} [CommRing A] {x y : A} {e : ℤ} (he : Sign e)
    (H : x=(e:A)*y) : PM x y := by
  rcases he with e|e
  · exact Or.inl (by simpa [e] using H)
  · exact Or.inr (by simpa [e] using H)

#print axioms signed_pairs
#print axioms r_projections
#print axioms depth_compare
end ThreePrimeResidual.SharedEdge.Balanced

