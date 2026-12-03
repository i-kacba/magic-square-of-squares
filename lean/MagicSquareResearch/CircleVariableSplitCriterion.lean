import MagicSquareResearch.CircleVariableSplitFamily

/-! A rank or rational-point computation can now be supplied once for each surviving
absolute class, on either choice of sign. The geometric endpoint is uniform. -/
namespace MagicSquareCircleVariableSplit
open MagicSquareCoupled

private def axis (m n : ℚ) : Prop := m=0 ∨ n=0 ∨ m=n ∨ m= -n

/-- All nonbranch abscissae are images of the four projective axes. -/
def AxisCurve (u v d : ℚ) : Prop :=
  let g := 2*u*v
  let h := u^2+v^2
  let K := d*g*h
  ∀ x y : ℚ, y^2=x*(x-d*g^2)*(x-d*h^2) → y≠0 →
    x=K ∨ x= -K ∨ v*x=u*K ∨ u*x=v*K

private theorem projected {u v d m n : ℚ} (regular : off u v≠0)
    (curve : AxisCurve u v d) (dn : d≠0) (nz : quartic u v m n≠0)
    (sq : IsSquare (d*quartic u v m n)) : axis m n := by
  let K := d*(2*u*v)*(u^2+v^2)
  have uv : u*v≠0 := (mul_ne_zero_iff.mp regular).1
  have diff : v^2-u^2≠0 := (mul_ne_zero_iff.mp regular).2
  have hp : u^2+v^2≠0 := by
    intro e
    exact (mul_ne_zero_iff.mp uv).1 (by nlinarith only [sq_nonneg u,sq_nonneg v,e])
  have kn : K≠0 := by
    dsimp [K]
    exact mul_ne_zero (mul_ne_zero dn (by rw [mul_assoc]; exact mul_ne_zero (by norm_num) uv)) hp
  have pm : v-u≠0 := by intro e; exact diff (by rw [sub_eq_zero.mp e]; ring)
  have pp : v+u≠0 := by intro e; exact diff (by linear_combination (v-u)*e)
  have den : u*m-v*n≠0 := by
    intro e
    apply nz
    unfold quartic
    rw [show u^2*m^2-v^2*n^2=0 by linear_combination (u*m+v*n)*e,mul_zero]
  obtain ⟨s,S⟩ := sq.exists_sq
  have sn : s≠0 := by intro e; simp [e,dn,nz] at S
  let x := K*(v*m-u*n)/(u*m-v*n)
  let y := K*(v^2-u^2)*s/(u*m-v*n)^2
  have eq : y^2=x*(x-d*(2*u*v)^2)*(x-d*(u^2+v^2)^2) := twist_map S.symm den
  have yn : y≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero kn diff) sn) (pow_ne_zero _ den)
  have X : x*(u*m-v*n)=K*(v*m-u*n) := ((div_eq_iff den).mp (rfl : K*(v*m-u*n)/(u*m-v*n)=x)).symm
  change ∀ x y : ℚ, _ → _ → x=K ∨ x= -K ∨ v*x=u*K ∨ u*x=v*K at curve
  rcases curve x y eq yn with e|e|e|e
  · have H : K*((v-u)*(m+n))=0 := by linear_combination -X+(u*m-v*n)*e
    right; right; right
    linarith only [(mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left kn)).resolve_left pm]
  · have H : K*((v+u)*(m-n))=0 := by linear_combination -X+(u*m-v*n)*e
    exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left kn)).resolve_left pp))))
  · have H : K*((v^2-u^2)*m)=0 := by linear_combination -v*X+(u*m-v*n)*e
    exact Or.inl ((mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left kn)).resolve_left diff)
  · have H : K*((v^2-u^2)*n)=0 := by linear_combination -u*X+(u*m-v*n)*e
    exact Or.inr (Or.inl ((mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left kn)).resolve_left diff))

/-- The arithmetic input for one fiber. Signs can be chosen independently for
different absolute classes. Either sign can be used, since the chart rotates. -/
def CoversAxes (u v : ℤ) : Prop := ∀ d : ℤ, Squarefree d →
    d.natAbs ∣ (support u v).natAbs → ((d:ZMod 8)=1 ∨ (d:ZMod 8)= -1) →
    ((u:ZMod 5)^2+(v:ZMod 5)^2≠0 → (d:ZMod 5)=1 ∨ (d:ZMod 5)= -1) →
    AxisCurve u v d ∨ AxisCurve u v (-(d:ℚ))

theorem individual_of_axis_curves {k z w : ℚ} {u v : ℤ}
    (cp : IsCoprime u v) (odd : Odd (u+v)) (base : k*ht (u:ℚ) v=4*off (u:ℚ) v)
    (reg : off (u:ℚ) v≠0) (cert : CoversAxes u v) (circle : z^2+w^2=1) :
    corners (k*w) ↔ z=0 ∨ w=0 := by
  have hk : k≠0 := by intro e; simp [e,reg] at base
  constructor
  · intro test
    obtain ⟨m,n,cp2,param⟩ := (corners_iff_parameter _).mp test
    have H := cover_equation base param circle
    have hmn : ht (m:ℚ) n≠0 := by
      intro e
      have z0 := sq_eq_zero_iff.mp e
      have a : (m:ℚ)=0 := by nlinarith only [z0,sq_nonneg (m:ℚ),sq_nonneg (n:ℚ)]
      have b : (n:ℚ)=0 := by nlinarith only [z0,sq_nonneg (m:ℚ),sq_nonneg (n:ℚ)]
      have ma : m=0 := by exact_mod_cast a
      have nb : n=0 := by exact_mod_cast b
      obtain ⟨i,j,h⟩ := cp2
      simp [ma,nb] at h
    by_cases zero : quartic u v m n*partner u v m n=0
    · left
      have eq : quartic (u:ℚ) v m n*partner (u:ℚ) v m n=0 := by unfold partner quartic at *; exact_mod_cast zero
      rw [eq,eq_comm,pow_eq_zero_iff (by decide : 2≠0)] at H
      exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hmn)).resolve_right reg
    · right
      have sq : IsSquare (quartic u v m n*partner u v m n) := by
        apply Rat.isSquare_intCast_iff.mp
        refine (isSquare_iff_exists_sq _).mpr ⟨z*off (u:ℚ) v*ht (m:ℚ) n,?_⟩
        simpa [partner,quartic] using H
      obtain ⟨d,sf,dv,dy,fi,a,b⟩ := filtered_classes odd cp2 (mul_ne_zero_iff.mp zero).1 sq
      have dr : (d:ℚ)≠0 := by exact_mod_cast sf.ne_zero
      have qa : IsSquare ((d:ℚ)*quartic (u:ℚ) v m n) := by simpa [quartic] using Rat.isSquare_intCast_iff.mpr a
      have qb : IsSquare ((d:ℚ)*partner (u:ℚ) v m n) := by simpa [partner,quartic] using Rat.isSquare_intCast_iff.mpr b
      have nr : quartic (u:ℚ) v m n*partner (u:ℚ) v m n≠0 := by unfold partner quartic at *; exact_mod_cast zero
      have ax : axis (m:ℚ) n := by
        rcases cert d sf dv dy fi with yes|yes
        · exact projected reg yes dr (mul_ne_zero_iff.mp nr).1 qa
        · have rr := (rotation (u:ℚ) v m n).1
          have B : IsSquare (-(d:ℚ)*quartic (u:ℚ) v ((m:ℚ)+n) ((n:ℚ)-m)) := by simpa [rr] using qb
          have A := projected reg yes (neg_ne_zero.mpr dr) (by rw [rr]; exact neg_ne_zero.mpr (mul_ne_zero_iff.mp nr).2) B
          rcases A with e|e|e|e
          · right; right; right; linarith
          · right; right; left; linarith
          · left; linarith
          · right; left; linarith
      have off0 : off (m:ℚ) n=0 := by rcases ax with e|e|e|e <;> simp [e,off]
      rw [off0,mul_zero] at param
      exact (mul_eq_zero.mp ((mul_eq_zero.mp param).resolve_right hmn)).resolve_left hk
  · have c := (corners_iff_parameter k).mpr ⟨u,v,cp,base⟩
    rintro (rfl|rfl)
    · rcases sq_eq_one_iff.mp (by simpa using circle : w^2=1) with e|e
      · simpa [e] using c
      · simpa [e,corners,sub_eq_add_neg] using And.intro c.2 c.1
    · norm_num [corners]

#print axioms individual_of_axis_curves
end MagicSquareCircleVariableSplit
