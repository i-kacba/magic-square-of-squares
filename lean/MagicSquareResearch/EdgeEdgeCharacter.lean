import MagicSquareResearch.GlobalQuartetBlocks
import MagicSquareResearch.CollisionCurve

/-! No signed three-phase product on both edges and one corner. -/
namespace GlobalQuartet

/-- The phase is the square of a rational point on the unit circle. -/
def RationalHalf (z : ℂ) : Prop :=
  ∃ x y : ℚ, x^2+y^2=1 ∧ z=(phase x y)^2

private theorem phase_square (x y : ℚ) :
    (phase x y)^2=phase (x^2-y^2) (2*x*y) := by
  apply Complex.ext <;>
    simp [pow_two,Complex.mul_re,Complex.mul_im,phase_re,phase_im]; ring

private theorem phase_negate (x y : ℚ) : phase (-x) (-y)= -phase x y := by
  apply Complex.ext <;> simp [phase_re,phase_im]

theorem RationalHalf.neg {z : ℂ} (h : RationalHalf z) : RationalHalf (-z) := by
  obtain ⟨x,y,n,e⟩ := h
  have rot : phase (-y) x=Complex.I*phase x y := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,phase_re,phase_im]
  refine ⟨-y,x,by nlinarith only [n],?_⟩
  rw [e,rot,mul_pow,Complex.I_sq,neg_one_mul]

theorem RationalHalf.inv {z : ℂ} (h : RationalHalf z) : RationalHalf z⁻¹ := by
  obtain ⟨x,y,n,e⟩ := h
  have prod : phase x y*phase x (-y)=1 := by
    apply Complex.ext
    · simp [Complex.mul_re,phase_re,phase_im]
      exact_mod_cast (show x*x+y*y=1 by nlinarith only [n])
    · simp [Complex.mul_im,phase_re,phase_im]
      ring
  refine ⟨x,-y,by simpa using n,?_⟩
  rw [e,←inv_pow,inv_eq_of_mul_eq_one_right prod]

private theorem half_coordinates {x c : ℚ} (h : RationalHalf (phase x c)) :
    ∃ r s : ℚ, r^2+s^2=1 ∧ x=r^2-s^2 ∧ c=2*r*s := by
  obtain ⟨r,s,n,e⟩ := h
  rw [phase_square] at e
  have R := congrArg Complex.re e
  have I := congrArg Complex.im e
  simp only [phase_re] at R
  simp only [phase_im] at I
  exact ⟨r,s,n,by exact_mod_cast R,by exact_mod_cast I⟩

private theorem half_flip_real {x c : ℚ} (h : RationalHalf (phase x c)) :
    RationalHalf (phase (-x) c) := by
  obtain ⟨r,s,n,X,C⟩ := half_coordinates h
  refine ⟨s,r,by nlinarith only [n],?_⟩
  rw [phase_square,X,C]
  congr 1 <;> ring

/-- The two signed roots of the normalized opposite squares produce the
half angle for every phase orientation allowed by `Projects`. -/
theorem rationalHalf_of_pair {U : ℂˣ} {c r s : ℚ}
    (p : Projects U c) (hp : r^2=1+c) (hm : s^2=1-c) :
    RationalHalf (U:ℂ) := by
  obtain ⟨x,n,P⟩ := p
  have norm : (r*s)^2=1-c^2 := by rw [mul_pow,hp,hm]; ring
  have casesX : x=r*s ∨ x= -(r*s) := by
    have H : (x-r*s)*(x+r*s)=0 := by nlinarith only [n,norm]
    rcases mul_eq_zero.mp H with H|H <;> [left; right] <;> linarith only [H]
  have build {t : ℚ} (h : t^2=1-c) (X : x=r*t) : RationalHalf (phase x c) := by
    let a := (r+t)/2
    let b := (r-t)/2
    have circle : a^2+b^2=1 := by dsimp [a,b]; linear_combination hp/2+h/2
    have A : a^2-b^2=x := by dsimp [a,b]; linear_combination -X
    have B : 2*a*b=c := by dsimp [a,b]; linear_combination hp/2-h/2
    exact ⟨a,b,circle,by rw [phase_square,A,B]⟩
  have H : RationalHalf (phase x c) := by
    rcases casesX with X|X
    · exact build hm X
    · exact build (t:= -s) (by simpa using hm) (by simpa using X)
  rcases P with P|P
  · simpa only [P] using H
  · simpa only [P] using H.neg

private theorem half_angles {x y z w : ℚ}
    (hu : x^2+y^2=1) (hv : z^2+w^2=1)
    (H : 2*x*y+2*z*w=4*(x*z-y*w)*(x*w+y*z)) :
    2*x*y=2*z*w ∨ 2*x*y+2*z*w=0 := by
  let mr := x*z-y*w
  let mi := x*w+y*z
  let nr := x*z+y*w
  let ni := y*z-x*w
  change 2*x*y+2*z*w=4*mr*mi at H
  have M : mr^2+mi^2=1 := by dsimp [mr,mi]; linear_combination (z^2+w^2)*hu+hv
  have N : nr^2+ni^2=1 := by dsimp [nr,ni]; linear_combination (z^2+w^2)*hu+hv
  have sum : 2*mi*nr=2*x*y+2*z*w := by
    dsimp [mi,nr]
    linear_combination 2*z*w*hu+2*x*y*hv
  have diff : 2*mr*ni=2*x*y-2*z*w := by
    dsimp [mr,ni]
    linear_combination 2*x*y*hv-2*z*w*hu
  by_cases hm : mi=0
  · right
    simpa [hm] using H
  have align : nr=2*mr := by
    apply mul_left_cancel₀ hm
    linear_combination sum/2+H/2
  have X₁ : 4*mr^2-1= -ni^2 := by
    rw [align] at N
    nlinarith only [N]
  have X₄ : 4*mr^2-4= -4*mi^2 := by linarith only [M]
  have ordinate := MagicSquareCollisionCurve.zero_ordinate (4*mr^2) (4*mr*mi*ni) (by
    unfold MagicSquareCollisionCurve.OnCurve
    rw [X₁,X₄]
    ring)
  rcases (mul_eq_zero.mp ordinate) with Z|Z
  · have R : mr=0 := (mul_eq_zero.mp ((mul_eq_zero.mp Z).resolve_right hm)).resolve_left (by decide)
    right
    simpa [R] using H
  · left
    rw [Z] at diff
    linarith only [diff]

private theorem no_average {X Y c d : ℚ}
    (u : RationalHalf (phase X c)) (v : RationalHalf (phase Y d))
    (distinct : |c|≠|d|) (nonzero : c+d≠0) :
    X*d+c*Y ≠ (c+d)/2 := by
  intro E
  obtain ⟨x,y,hu,X',C⟩ := half_coordinates u
  obtain ⟨z,w,hv,Y',D⟩ := half_coordinates v
  rw [X',Y',C,D] at E
  have H : 2*x*y+2*z*w=4*(x*z-y*w)*(x*w+y*z) := by linear_combination -2*E
  rcases half_angles hu hv H with same|zero
  · exact distinct (by simpa only [C,D] using congrArg abs same)
  · exact nonzero (by simpa only [C,D] using zero)

private theorem abs_project_im {z : ℂˣ} {c : ℚ} (h : Projects z c) :
    |(z:ℂ).im|=(|c|:ℚ) := by
  obtain ⟨x,_,H|H⟩ := h <;> simp [H,phase_im]

private theorem neg_offset {z : ℂˣ} {c : ℚ} (p : Projects z c) : Projects z (-c) := by
  obtain ⟨x,n,H⟩ := p
  exact ⟨-x,by simpa using n,by simpa [phase_negate,or_comm] using H⟩

/-- The product of phases on the two edges cannot project to their
arithmetic mean when the edge magnitudes are distinct and the mean is nonzero. -/
theorem product_cannot_project_average {U V : ℂˣ} {c d : ℚ}
    (u : Projects U c) (v : Projects V d)
    (hu : RationalHalf (U:ℂ)) (hv : RationalHalf (V:ℂ))
    (distinct : |c|≠|d|) (nonzero : c+d≠0) :
    ¬Projects (U*V) ((c+d)/2) := by
  intro P
  have PI := abs_project_im P
  obtain ⟨X,_,Ueq⟩ := u
  obtain ⟨Y,_,Veq⟩ := v
  have H : RationalHalf (phase X c) := by
    rcases Ueq with e|e
    · simpa only [e] using hu
    · simpa only [e,neg_neg] using hu.neg
  have J : RationalHalf (phase Y d) := by
    rcases Veq with e|e
    · simpa only [e] using hv
    · simpa only [e,neg_neg] using hv.neg
  have I : (phase X c*phase Y d).im=((X*d+c*Y:ℚ):ℝ) := by
    simp [Complex.mul_im,phase_re,phase_im]
  have E : |X*d+c*Y|=|(c+d)/2| := by
    rcases Ueq with he|he <;> rcases Veq with hf|hf <;>
      simp only [Units.val_mul,he,hf,neg_mul,mul_neg,neg_neg,Complex.neg_im,abs_neg,I,
        ←Rat.cast_abs] at PI <;> exact_mod_cast PI
  rcases abs_eq_abs.mp E with E|E
  · exact no_average H J distinct nonzero E
  · exact no_average (half_flip_real H) (half_flip_real J) distinct nonzero (by linarith only [E])

private theorem oriented_project {U : ℂˣ} {c : ℚ} (p : Projects U c) (s : Bool) :
    Projects (if s then U else U⁻¹) c := by cases s <;> first | exact p | exact inverse_projects p

private theorem oriented_half {U : ℂˣ} (p : RationalHalf (U:ℂ)) (s : Bool) :
    RationalHalf ((if s then U else U⁻¹ : ℂˣ):ℂ) := by
  cases s
  · simpa using p.inv
  · exact p

/-- Both corner choices and every orientation of the three factors.
The edges may be supplied in either order. -/
theorem signed_edge_edge_corner_product {U V W : ℂˣ} {c d : ℚ} (minus : Bool)
    (u : Projects U c) (v : Projects V d)
    (corner : Projects W ((c+(if minus then -d else d))/2))
    (hu : RationalHalf (U:ℂ)) (hv : RationalHalf (V:ℂ))
    (distinct : |c|≠|d|) (nonzero : c+(if minus then -d else d)≠0)
    (su sv sw : Bool) :
    let A := if su then U else U⁻¹
    let B := if sv then V else V⁻¹
    let C := if sw then W else W⁻¹
    A*B*C≠1 ∧ A*B*C≠ -1 := by
  let A := if su then U else U⁻¹
  let B := if sv then V else V⁻¹
  let C := if sw then W else W⁻¹
  let d' := if minus then -d else d
  have P : Projects B d' := by
    have h := oriented_project v sv
    cases minus <;> first | exact h | exact neg_offset h
  have H : |c|≠|d'| := by cases minus <;> simpa [d'] using distinct
  have bad := product_cannot_project_average (oriented_project u su) P
    (oriented_half hu su) (oriented_half hv sv) H nonzero
  have Q : Projects C⁻¹ ((c+d')/2) := inverse_projects (oriented_project corner sw)
  change A*B*C≠1 ∧ A*B*C≠ -1
  constructor
  · intro E
    have K : A*B=C⁻¹ := calc
      A*B=(A*B*C)*C⁻¹ := by group
      _=C⁻¹ := by rw [E,one_mul]
    exact bad (K ▸ Q)
  · intro E
    have K : A*B= -C⁻¹ := calc
      A*B=(A*B*C)*C⁻¹ := by group
      _= -C⁻¹ := by rw [E,neg_one_mul]
    exact bad (K ▸ negative_projects Q)

#print axioms rationalHalf_of_pair
#print axioms product_cannot_project_average
#print axioms signed_edge_edge_corner_product
end GlobalQuartet
