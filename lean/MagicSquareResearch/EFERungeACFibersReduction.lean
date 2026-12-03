import MagicSquareResearch.EFEPhaseFibers
import MagicSquareResearch.EFERungeBDLaurent
import MagicSquareResearch.EFEExceptionalBounds

/-! Reduction of the positive x chart at the split component killing a². -/
namespace ThreePrimeResidual.EFERunge.ACFibers

open EFEPhaseFibers EFERungeBD

private def Observes {R : Type*} [CommRing R] (f : G →+* R) (z : K) (w : R) : Prop :=
  ∃ (d n : G), IsUnit (f d) ∧ z * emb d = emb n ∧ w * f d = f n

private theorem Observes.integer {R : Type*} [CommRing R] (f : G →+* R) (z : G) :
    Observes f (emb z) (f z) :=
  ⟨1,z,by simp,by simp,by simp⟩

private theorem Observes.add {R : Type*} [CommRing R] {f : G →+* R}
    {z w : K} {u v : R} (a : Observes f z u) (b : Observes f w v) :
    Observes f (z+w) (u+v) := by
  obtain ⟨d,n,D,N,N'⟩ := a
  obtain ⟨e,m,E,M,M'⟩ := b
  refine ⟨d*e,n*e+m*d,by simpa only [map_mul] using D.mul E,?_,?_⟩
  · calc (z+w)*emb (d*e) = (z*emb d)*emb e+(w*emb e)*emb d := by rw [map_mul]; ring
         _ = emb (n*e+m*d) := by rw [N,M,map_add,map_mul,map_mul]
  · calc (u+v)*f (d*e) = (u*f d)*f e+(v*f e)*f d := by rw [map_mul]; ring
         _ = f (n*e+m*d) := by rw [N',M',map_add,map_mul,map_mul]

private theorem Observes.mul {R : Type*} [CommRing R] {f : G →+* R}
    {z w : K} {u v : R} (a : Observes f z u) (b : Observes f w v) :
    Observes f (z*w) (u*v) := by
  obtain ⟨d,n,D,N,N'⟩ := a
  obtain ⟨e,m,E,M,M'⟩ := b
  refine ⟨d*e,n*m,by simpa only [map_mul] using D.mul E,?_,?_⟩
  · calc (z*w)*emb (d*e) = (z*emb d)*(w*emb e) := by rw [map_mul]; ring
         _ = emb (n*m) := by rw [N,M,map_mul]
  · calc (u*v)*f (d*e) = (u*f d)*(v*f e) := by rw [map_mul]; ring
         _ = f (n*m) := by rw [N',M',map_mul]

private theorem Observes.pow {R : Type*} [CommRing R] {f : G →+* R}
    {z : K} {w : R} (a : Observes f z w) (n : ℕ) :
    Observes f (z^n) (w^n) := by
  induction n with
  | zero => simpa using Observes.integer f 1
  | succ n ih => simpa only [pow_succ] using ih.mul a

private theorem Observes.unique {R : Type*} [CommRing R] {f : G →+* R}
    {z : K} {u v : R} (a : Observes f z u) (b : Observes f z v) : u=v := by
  obtain ⟨d,n,D,N,N'⟩ := a
  obtain ⟨e,m,E,M,M'⟩ := b
  have H : n*e=m*d := by
    apply IsFractionRing.injective G K
    rw [map_mul,map_mul,←N,←M]
    ring
  apply (D.mul E).mul_left_inj.mp
  calc u*(f d*f e) = f (n*e) := by rw [←mul_assoc,N',map_mul]
       _ = f (m*d) := congrArg f H
       _ = v*(f d*f e) := by rw [map_mul,←M']; ring

def Nonnegative (P : Terms) : Prop := ∀ t ∈ P, 0 ≤ t.1 ∧ 0 ≤ t.2.1

instance (P : Terms) : Decidable (Nonnegative P) :=
  inferInstanceAs (Decidable (∀ t ∈ P, 0 ≤ t.1 ∧ 0 ≤ t.2.1))

def nonnegativeEval {R : Type*} [CommRing R] (x y : R) (P : Terms) : R :=
  (P.map fun m => (m.2.2:R)*x^m.1.toNat*y^m.2.1.toNat).sum

def multiplyY (P : Terms) : Terms := multiply [(0,1,1)] P

private theorem Observes.eval {R : Type*} [CommRing R] {f : G →+* R}
    {x y : K} {X Y : R} (hx : Observes f x X) (hy : Observes f y Y) :
    ∀ (P : Terms), Nonnegative P → Observes f (eval x y P) (nonnegativeEval X Y P) := by
  intro P
  induction P with
  | nil => intro _; simpa [nonnegativeEval] using Observes.integer f 0
  | cons m P ih =>
    intro H
    have hm := H m (by simp)
    have hP : Nonnegative P := fun t ht => H t (by simp [ht])
    have e₁ : x^m.1 = x^m.1.toNat := by rw [←zpow_natCast,Int.toNat_of_nonneg hm.1]
    have e₂ : y^m.2.1 = y^m.2.1.toNat := by rw [←zpow_natCast,Int.toNat_of_nonneg hm.2]
    have e : Observes f (m.2.2:K) (m.2.2:R) := by simpa using Observes.integer f (m.2.2:G)
    simp only [eval_cons,nonnegativeEval,List.map_cons,List.sum_cons,termEval,e₁,e₂]
    exact ((e.mul (hx.pow _)).mul (hy.pow _)).add (ih hP)

private theorem observes_phase {R : Type*} [CommRing R] {f : G →+* R}
    {a : G} (ha : a≠0) (unit : IsUnit (f ((star a)^2))) {u : R}
    (eq : u*f ((star a)^2)=f (a^2)) : Observes f (phase a) u := by
  refine ⟨(star a)^2,a^2,unit,?_,eq⟩
  have hn : star a ≠ 0 := by simpa using ha
  have nz : emb ((star a)^2) ≠ 0 := emb_ne (pow_ne_zero _ hn)
  exact div_mul_cancel₀ _ nz

private theorem nonzero_phase {a : G} (ha : a≠0) : phase a≠0 :=
  div_ne_zero (emb_ne (pow_ne_zero _ ha)) (emb_ne (pow_ne_zero _ (by simpa using ha)))

/-- At the component of a of order p² the phase of a is zero. The curve
and the positive x presentation may then both be evaluated at x=0. -/
theorem reduce_positive_x {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) {a c z : G} (na : normZ a=p) (nc : normZ c=r)
    {F H : Terms} (Fpos : Nonnegative F) (Hpos : Nonnegative (multiplyY H))
    (Fzero : eval (phase a) (phase c) F = 0)
    (value : eval (phase a) (phase c) H = emb z) :
    ∃ (f : G →+* ZMod (p^2)) (y : ZMod (p^2)),
      nonnegativeEval 0 y F = 0 ∧ nonnegativeEval 0 y (multiplyY H) = y*f z := by
  obtain ⟨P⟩ := component hp po na
  have a0 := generator_ne hp na
  have c0 := generator_ne hr nc
  have ax : Observes P.f (phase a) 0 :=
    observes_phase a0 (by simpa only [map_pow] using P.other.pow 2)
      (by simp only [zero_mul,map_pow,P.kill])
  have unit : IsUnit (P.f ((star c)^2)) := by
    simpa only [map_pow] using (norm_units hp hr pr nc P.f).2.pow 2
  obtain ⟨y,ey⟩ := EFEExceptional.unit_ratio (a:=P.f (c^2)) unit
  have cy := observes_phase c0 unit ey
  refine ⟨P.f,y,?_,?_⟩
  · have H := (ax.eval cy F Fpos)
    rw [Fzero] at H
    exact H.unique (by simpa using Observes.integer P.f 0)
  · have H' := ax.eval cy (multiplyY H) Hpos
    have eval_shift : eval (phase a) (phase c) (multiplyY H) = phase c * emb z := by
      rw [multiplyY,eval_multiply _ _ (nonzero_phase a0) (nonzero_phase c0),value]
      simp [termEval]
    rw [eval_shift] at H'
    exact H'.unique (cy.mul (Observes.integer P.f z))

#print axioms reduce_positive_x
end ThreePrimeResidual.EFERunge.ACFibers
