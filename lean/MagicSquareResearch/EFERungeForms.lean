import MagicSquareResearch.EFERungeCompositeIntegral

/-! Evaluation of one-sided Laurent presentations on the physical phases. -/
namespace ThreePrimeResidual.EFERunge
open EFEPhaseFibers

abbrev Form := List (ℤ × ℕ × ℕ × ℕ)

def evaluate {R : Type*} [CommRing R] (l : Form) (u v w : R) : R :=
  (l.map fun t => (t.1:R)*u^t.2.1*v^t.2.2.1*w^t.2.2.2).sum

def weight (l : Form) : ℕ := (l.map fun t => t.1.natAbs).sum

private theorem away_eval {d : G} {u v w : K} (hu : Away d u) (hv : Away d v) (hw : Away d w)
    (l : Form) : Away d (evaluate l u v w) := by
  induction l with
  | nil => simpa [evaluate] using Away.integer d 0
  | cons t l ih =>
    have c : Away d (t.1:K) := by simpa using Away.integer d (t.1:G)
    exact (((c.mul (hu.pow _)).mul (hv.pow _)).mul (hw.pow _)).add ih

private theorem away_phase {d a : G} (ha : a≠0) (h : star a∣d) : Away d (phase a) := by
  have E := (Away.fraction (v:=star a) (by simpa using ha) h a).pow 2
  simpa only [phase,map_pow,div_pow] using E

private theorem away_bar {d a : G} (ha : a≠0) (h : a∣d) : Away d (phase a)⁻¹ := by
  have E := (Away.fraction ha h (star a)).pow 2
  simpa only [phase,map_pow,inv_div,div_pow] using E

private theorem above_norm {a : G} {p : ℕ} (h : normZ a=p) : a∣(p:G) ∧ star a∣(p:G) := by
  rw [←Int.cast_natCast,←h,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  exact ⟨dvd_mul_right ..,dvd_mul_left ..⟩

noncomputable abbrev intoComplex : K →+* ℂ := IsFractionRing.lift GaussianInt.toComplex_injective

private theorem complex_emb (a : G) : intoComplex (emb a)=(a:ℂ) :=
  IsFractionRing.lift_algebraMap .. 

private theorem phase_norm {a : G} (ha : a≠0) : ‖intoComplex (phase a)‖=1 := by
  have nz : ‖(a:ℂ)‖≠0 := norm_ne_zero_iff.mpr (by simpa using ha)
  simp only [phase,map_div₀,map_pow,complex_emb,norm_div,norm_pow,GaussianInt.toComplex_star,
    Complex.norm_conj,div_self (pow_ne_zero 2 nz)]

private theorem eval_bound {u v w : K} (hu : ‖intoComplex u‖=1) (hv : ‖intoComplex v‖=1)
    (hw : ‖intoComplex w‖=1) (l : Form) : ‖intoComplex (evaluate l u v w)‖ ≤ (weight l:ℝ) := by
  induction l with
  | nil => simp [evaluate,weight]
  | cons t l ih =>
    let z := (t.1:K)*u^t.2.1*v^t.2.2.1*w^t.2.2.2
    have H : ‖intoComplex z‖=(t.1.natAbs:ℝ) := by
      simp [z,norm_mul,norm_pow,hu,hv,hw,Complex.norm_intCast]
    change ‖intoComplex (z+evaluate l u v w)‖ ≤ ((t.1.natAbs+weight l:ℕ):ℝ)
    rw [map_add,Nat.cast_add]
    exact (norm_add_le ..).trans (add_le_add H.le ih)

/-- Representations in x, 1/x, y and 1/y (the other variable is Laurent).
The coefficient sum of the first formula bounds both Gaussian coordinates. -/
private theorem bounded_of_gluing {p r : ℕ} {a c : G} (a0 : a≠0) (c0 : c≠0)
    (na : normZ a=p) (nc : normZ c=r) (xp xm yp ym : Form) {z : K}
    (glue : Away (star a*(r:G)) z → Away (a*(r:G)) z →
      Away (star c*(p:G)) z → Away (c*(p:G)) z → ∃ h : G, z=emb h)
    (X : z=evaluate xp (phase a) (phase c) (phase c)⁻¹)
    (X' : z=evaluate xm (phase a)⁻¹ (phase c) (phase c)⁻¹)
    (Y : z=evaluate yp (phase c) (phase a) (phase a)⁻¹)
    (Y' : z=evaluate ym (phase c)⁻¹ (phase a) (phase a)⁻¹) :
    ∃ h : G, z=emb h ∧ ‖(h:ℂ)‖≤(weight xp:ℝ) := by
  have an := above_norm na
  have cn := above_norm nc
  obtain ⟨h,E⟩ := glue
    (X ▸ away_eval (away_phase a0 (dvd_mul_right ..))
      (away_phase c0 (dvd_mul_of_dvd_right cn.2 _)) (away_bar c0 (dvd_mul_of_dvd_right cn.1 _)) xp)
    (X' ▸ away_eval (away_bar a0 (dvd_mul_right ..))
      (away_phase c0 (dvd_mul_of_dvd_right cn.2 _)) (away_bar c0 (dvd_mul_of_dvd_right cn.1 _)) xm)
    (Y ▸ away_eval (away_phase c0 (dvd_mul_right ..))
      (away_phase a0 (dvd_mul_of_dvd_right an.2 _)) (away_bar a0 (dvd_mul_of_dvd_right an.1 _)) yp)
    (Y' ▸ away_eval (away_bar c0 (dvd_mul_right ..))
      (away_phase a0 (dvd_mul_of_dvd_right an.2 _)) (away_bar a0 (dvd_mul_of_dvd_right an.1 _)) ym)
  refine ⟨h,E,?_⟩
  rw [←complex_emb,←E,X]
  exact eval_bound (phase_norm a0) (phase_norm c0) (by simp [norm_inv,phase_norm c0]) xp

/-- Representations in x, 1/x, y and 1/y (the other variable is Laurent).
The coefficient sum of the first formula bounds both Gaussian coordinates. -/
theorem bounded_physical_value {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (ro : r%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r)
    (xp xm yp ym : Form) {z : K}
    (X : z=evaluate xp (phase a) (phase c) (phase c)⁻¹)
    (X' : z=evaluate xm (phase a)⁻¹ (phase c) (phase c)⁻¹)
    (Y : z=evaluate yp (phase c) (phase a) (phase a)⁻¹)
    (Y' : z=evaluate ym (phase c)⁻¹ (phase a) (phase a)⁻¹) :
    ∃ h : G, z=emb h ∧ ‖(h:ℂ)‖≤(weight xp:ℝ) :=
  bounded_of_gluing (generator_ne hp na) (generator_ne hr nc) na nc xp xm yp ym
    (four_charts hp hr pr po ro na nc) X X' Y Y'

theorem bounded_composite_value {a c : G} (A : EFEComposite.Primitive a) (C : EFEComposite.Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1<normZ a) (cg : 1<normZ c)
    (cop : (normZ a).natAbs.Coprime (normZ c).natAbs)
    (xp xm yp ym : Form) {z : K}
    (X : z=evaluate xp (phase a) (phase c) (phase c)⁻¹)
    (X' : z=evaluate xm (phase a)⁻¹ (phase c) (phase c)⁻¹)
    (Y : z=evaluate yp (phase c) (phase a) (phase a)⁻¹)
    (Y' : z=evaluate ym (phase c)⁻¹ (phase a) (phase a)⁻¹) :
    ∃ h : G, z=emb h ∧ ‖(h:ℂ)‖≤(weight xp:ℝ) := by
  have n {g : G} (pos : 1<normZ g) : normZ g=((normZ g).toNat:ℤ) :=
    (Int.toNat_of_nonneg (by omega)).symm
  apply bounded_of_gluing (EFEComposite.nonzero_of_norm_gt ag) (EFEComposite.nonzero_of_norm_gt cg)
    (n ag) (n cg) xp xm yp ym _ X X' Y Y'
  have castNorm {g : G} (pos : 1<normZ g) : ((normZ g).toNat:G) = (normZ g:G) := by
    exact_mod_cast (n pos).symm
  rw [castNorm ag,castNorm cg]
  exact four_composite_charts A C ao co cop

#print axioms bounded_physical_value
#print axioms bounded_composite_value
end ThreePrimeResidual.EFERunge
