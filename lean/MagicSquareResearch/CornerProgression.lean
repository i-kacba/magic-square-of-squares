import MagicSquareResearch.GlobalQuartetBlocks

/-! The two corners and either edge admit no signed character of
multiplicities 1, 1, 2 with value 1 or -1. -/
namespace GlobalQuartet

private theorem phase_mul_rat (x a y b : ℚ) :
    phase x a * phase y b = phase (x*y-a*b) (x*b+a*y) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,phase_re,phase_im]

private theorem phase_progression {X Y Z a b : ℚ}
    (hX : X^2+a^2=1) (hZ : Z^2+(a+b)^2=1) (hc : a+b≠0) :
    phase X a * phase Y b ≠ phase Z (a+b)^2 ∧
      phase X a * phase Y b ≠ -(phase Z (a+b)^2) := by
  let c := a+b
  let r := X*Z+a*c
  let s := a*Z-X*c
  change Z^2+c^2=1 at hZ
  change c≠0 at hc
  change phase X a * phase Y b ≠ phase Z c^2 ∧ phase X a * phase Y b ≠ -(phase Z c^2)
  have circ : r^2+s^2=1 := by
    calc r^2+s^2=(X^2+a^2)*(Z^2+c^2) := by dsimp [r,s]; ring
         _=1 := by rw [hX,hZ,one_mul]
  have first : a=c*r+Z*s := by dsimp [r,s]; linear_combination -a*hZ
  have conj_mul : phase X (-a)*phase Z c=phase r (-s) := by
    rw [phase_mul_rat]
    congr 1 <;> dsimp [r,s] <;> ring
  have cancel : phase X a*phase X (-a)=1 := by
    rw [phase_mul_rat]
    have x : X*X-a*(-a)=1 := by nlinarith only [hX]
    have y : X*(-a)+a*X=0 := by ring
    rw [x,y]
    simp [phase]
  have recover (v : ℂ) (eq : phase X a*phase Y b=v*phase Z c^2) :
      phase Y b=v*(phase Z c*phase r (-s)) := by
    calc
      phase Y b = (phase X a*phase Y b)*phase X (-a) := by
        rw [mul_right_comm,cancel,one_mul]
      _ = (v*phase Z c^2)*phase X (-a) := by rw [eq]
      _ = v*(phase Z c*(phase X (-a)*phase Z c)) := by rw [pow_two]; ac_rfl
      _ = _ := by rw [conj_mul]
  have im : (phase Z c*phase r (-s)).im=((c*r-Z*s:ℚ):ℝ) := by
    rw [phase_mul_rat,phase_im]
    push_cast
    ring
  constructor
  · intro eq
    have q := recover 1 (by simpa using eq)
    have second : b=c*r-Z*s := by
      have H := congrArg Complex.im q
      simp only [one_mul,phase_im,im] at H
      exact_mod_cast H
    have HR : c*(2*r-1)=0 := by dsimp [c] at *; linarith only [first,second]
    have rhalf : r=1/2 := by linarith only [(mul_eq_zero.mp HR).resolve_left hc]
    have disc : r^2=5*r^2-1 := by rw [rhalf]; norm_num
    have zero := circle_discriminant circ disc
    rw [rhalf,zero] at circ
    norm_num at circ
  · intro eq
    have q := recover (-1) (by simpa using eq)
    have second : b= -(c*r-Z*s) := by
      have H := congrArg Complex.im q
      simp only [neg_one_mul,Complex.neg_im,phase_im,im,←Rat.cast_neg] at H
      exact_mod_cast H
    have twice : 2*Z*s=c := by dsimp [c] at *; linarith only [first,second]
    have disc : (2*Z*r)^2=5*Z^2-1 := by
      linear_combination 4*Z^2*circ - (2*Z*s+c)*twice - hZ
    exact hc (circle_discriminant hZ disc)

/-- If the sum of the two projections is nonzero and is the third
projection, the first two phases cannot multiply to either signed square
of the third. Either orientation of each phase is allowed by Projects. -/
theorem projected_product_ne_square {U V W : ℂˣ} {a b : ℚ}
    (hU : Projects U a) (hV : Projects V b) (hW : Projects W (a+b)) (hc : a+b≠0) :
    U*V≠W^2 ∧ U*V≠ -(W^2) := by
  have no_one {U' : ℂˣ} (H : Projects U' a) : U'*V≠W^2 := by
    intro eq
    obtain ⟨X,hX,u⟩ := H
    obtain ⟨Y,_,v⟩ := hV
    obtain ⟨Z,hZ,w⟩ := hW
    obtain ⟨bad₁,bad₂⟩ := phase_progression (Y := Y) hX hZ hc
    have E : (U':ℂ)*(V:ℂ)=(W:ℂ)^2 := by
      simpa only [Units.val_mul,Units.val_pow_eq_pow_val] using
        congrArg (fun z : ℂˣ => (z:ℂ)) eq
    rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w <;>
      first
      | exact bad₁ (by simpa only [u,v,w,neg_mul,mul_neg,neg_neg,neg_sq] using E)
      | exact bad₂ (by simpa only [u,v,w,neg_mul,mul_neg,neg_neg,neg_sq] using
          (congrArg (fun z : ℂ => -z) E))
  refine ⟨no_one hU,?_⟩
  intro eq
  apply no_one (negative_projects hU)
  simpa only [neg_mul,neg_neg] using congrArg (fun z : ℂˣ => -z) eq

theorem projects_neg_coordinate {z : ℂˣ} {a : ℚ} (p : Projects z a) :
    Projects z (-a) := by
  obtain ⟨x,H,P⟩ := p
  have E : phase (-x) (-a) = -phase x a := by
    simp [phase]; ring
  exact ⟨-x,by simpa using H,by simpa [E,or_comm] using P⟩

private theorem third_squared {U V W : ℂˣ} {a b : ℚ} (hc : a+b≠0)
    (hU : Projects U a) (hV : Projects V b) (hW : Projects W (a+b)) :
    U*V*W^2≠1 ∧ U*V*W^2≠ -1 := by
  have H := projected_product_ne_square hU hV (inverse_projects hW) hc
  have recover : U*V = (U*V*W^2)*(W⁻¹)^2 := by group
  exact ⟨fun eq => H.1 (by simpa [eq] using recover),
    fun eq => H.2 (by simpa [eq] using recover)⟩

/-- All three choices of the doubled position and both edges. The phases
may be independently inverted by applying inverse_projects. -/
theorem projected_corner_progression {A B C : ℂˣ} {a b : ℚ}
    (hA : Projects A a) (hB : Projects B b)
    (minus : Bool) (hC : Projects C (a + (if minus then -b else b)))
    (ha : a≠0) (hb : b≠0) (hc : a + (if minus then -b else b)≠0)
    (doubled : Fin 3) :
    let V := A^(if doubled=0 then (2:ℕ) else 1) *
      B^(if doubled=1 then (2:ℕ) else 1) * C^(if doubled=2 then (2:ℕ) else 1)
    V≠1 ∧ V≠ -1 := by
  let t := if minus then -b else b
  have B' : Projects B t := by
    cases minus <;> first | exact hB | exact projects_neg_coordinate hB
  have ht : t≠0 := by cases minus <;> simp [t,hb]
  have C' : Projects C (a+t) := hC
  have A' : Projects A (a+t + -t) := by simpa using hA
  have B'' : Projects B (a+t + -a) := by
    convert B' using 1
    ring
  fin_cases doubled
  · have H := third_squared (by simpa using ha : a+t + -t≠0) C'
      (projects_neg_coordinate B') A'
    simpa [mul_assoc,mul_left_comm,mul_comm] using H
  · have H := third_squared (by convert ht using 1 <;> ring : a+t + -a≠0) C'
      (projects_neg_coordinate hA) B''
    simpa [mul_assoc,mul_left_comm,mul_comm] using H
  · simpa using third_squared hc hA B' C'

#print axioms projected_product_ne_square
#print axioms projected_corner_progression
end GlobalQuartet
