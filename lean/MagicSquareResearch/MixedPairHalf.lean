import MagicSquareResearch.SquarefreeDoublePairPhysical

/-! The doubled mixed pair of physical Gaussian words has a rational half-angle. -/

namespace MagicSquareCenter.MixedPairHalf

open GlobalQuartet GlobalQuartet.EdgeEdgeProgression
open ThreePrimeResidual ThreePrimeResidual.Physical
open SquarefreeDoublePair

private theorem flip_real {x y : ℚ} (h : RationalHalf (phase x y)) :
    RationalHalf (phase (-x) y) := by
  obtain ⟨a,b,n,E⟩ := h
  rw [phase_sq] at E
  have R := congrArg Complex.re E
  have I := congrArg Complex.im E
  simp only [phase_re] at R
  simp only [phase_im] at I
  have X : x = a^2-b^2 := by exact_mod_cast R
  have Y : y = 2*a*b := by exact_mod_cast I
  refine ⟨b,a,by linarith only [n],?_⟩
  rw [phase_sq,X,Y]
  congr 1 <;> ring

private theorem flip_imag {x y : ℚ} (h : RationalHalf (phase x y)) :
    RationalHalf (phase x (-y)) := by
  have E : -phase (-x) y = phase x (-y) := by
    apply Complex.ext <;> simp [phase_re,phase_im]
  exact E ▸ (flip_real h).neg

private theorem mul_half {U V : ℂ} (hU : RationalHalf U) (hV : RationalHalf V) :
    RationalHalf (U*V) := by
  obtain ⟨a,b,n,E⟩ := hU
  obtain ⟨c,d,m,F⟩ := hV
  refine ⟨a*c-b*d,a*d+b*c,?_,?_⟩
  · linear_combination (c^2+d^2)*n+m
  · rw [E,F,←mul_pow,phase_mul]

private theorem half_of_circle_projection {X Y u v r t : ℚ}
    (hu : RationalHalf (phase X u)) (hv : RationalHalf (phase Y v))
    (nx : X^2+u^2=1) (ny : Y^2+v^2=1)
    (circle : r^2+t^2=1) (high : u^2+2*r*u*v+v^2=t^2) :
    RationalHalf (phase r t) := by
  have roots : (r+u*v-X*Y)*(r+u*v+X*Y)=0 := by
    linear_combination circle+high-(Y^2)*nx-(1-u^2)*ny
  have build {Z : ℚ} (hz : RationalHalf (phase Z v)) (nz : Z^2+v^2=1)
      (R : r = X*Z-u*v) : RationalHalf (phase r t) := by
    let T := X*v+u*Z
    have product : RationalHalf (phase r T) := by
      rw [R,show T=X*v+u*Z from rfl,←phase_mul]
      exact mul_half hu hz
    have n : (X*Z-u*v)^2+T^2=1 := by
      dsimp [T]
      linear_combination (Z^2+v^2)*nx+nz
    have eq : (t-T)*(t+T)=0 := by
      rw [←R] at n
      linear_combination circle-n
    rcases mul_eq_zero.mp eq with E|E
    · rwa [show t=T by linarith only [E]]
    · rw [show t= -T by linarith only [E]]
      exact flip_imag product
  rcases mul_eq_zero.mp roots with E|E
  · exact build hv ny (by linarith only [E])
  · apply build (flip_real hv) (by simpa using ny)
    linear_combination E

/-- The high-pair equations retain a rational half-angle even when the geometric
certificate has forgotten the real parts and signs of the projected words. -/
theorem projected_pair_rational_half {U V : ℂˣ} {u v r t : ℚ}
    (pu : Projects U u) (pv : Projects V v)
    (hu : RationalHalf (U:ℂ)) (hv : RationalHalf (V:ℂ))
    (circle : r^2+t^2=1) (high : u^2+2*r*u*v+v^2=t^2) :
    RationalHalf (phase r t) := by
  obtain ⟨X,nx,E⟩ := pu
  obtain ⟨Y,ny,F⟩ := pv
  apply half_of_circle_projection _ _ nx ny circle high
  · rcases E with E|E
    · exact E ▸ hu
    · simpa only [E,neg_neg] using hu.neg
  · rcases F with F|F
    · exact F ▸ hv
    · simpa only [F,neg_neg] using hv.neg

/-- Changing the sign of the second high projection changes `r` to `-r`.
This retains the rational half-angle, with the two half-angle coordinates
interchanged. -/
theorem negHighRight_rational_half {r t : ℚ} (h : RationalHalf (phase r t)) :
    RationalHalf (phase (-r) t) :=
  flip_real h

/-- The half-angle condition implies the extra square in the tangent parameter. -/
theorem tangent_square_of_half {r t : ℚ} (ht : t≠0) (h : RationalHalf (phase r t)) :
    IsSquare (1+(t/(1+r))^2) := by
  obtain ⟨a,b,n,E⟩ := h
  rw [phase_sq] at E
  have hr := congrArg Complex.re E
  have hi := congrArg Complex.im E
  simp only [phase_re] at hr
  simp only [phase_im] at hi
  have R : r=a^2-b^2 := by exact_mod_cast hr
  have T : t=2*a*b := by exact_mod_cast hi
  have a0 : a≠0 := by
    intro ha
    exact ht (by simp [T,ha])
  have d : 1+r=2*a^2 := by linear_combination R-n
  have slope : t/(1+r)=b/a := by
    rw [d,T]
    field_simp
  refine (isSquare_iff_exists_sq _).mpr ⟨1/a,?_⟩
  rw [slope,div_pow,div_pow,one_pow]
  field_simp
  linarith only [n]

private theorem project_offset {w : GaussianInt} {e : ℕ} (he : 0<e)
    (norm : w.norm.natAbs=e^2) {u : ℚ} (fit : |u|=|(offset w:ℚ)/(e:ℚ)^2|) :
    ∃ U : ℂˣ, Projects U u ∧ RationalHalf (U:ℂ) := by
  have O : (w*w).im=offset w := by simp [offset,pow_two]
  have w0 : w≠0 := by
    rintro rfl
    exact (pow_ne_zero 2 he.ne') (by simpa using norm.symm)
  let U : ℂˣ := Units.mk0 _ (gaussPhase_ne_zero w0)
  have B : Projects U ((offset w:ℚ)/(e:ℚ)^2) := integer_phase_projects he norm O
  refine ⟨U,?_,word_rationalHalf he norm⟩
  rcases abs_eq_abs.mp fit with H|H
  · simpa only [H] using B
  · simpa only [H] using projects_neg_coordinate B

/-- Signed offsets from two actual words force the extra rational square
for every solution to the high-pair equations. -/
theorem word_pair_tangent_square {e : ℕ} (he : 0<e) {w z : GaussianInt}
    (wn : w.norm.natAbs=e^2) (zn : z.norm.natAbs=e^2) {u v r t : ℚ}
    (wu : |u|=|(offset w:ℚ)/(e:ℚ)^2|) (zv : |v|=|(offset z:ℚ)/(e:ℚ)^2|)
    (circ : CircleTest r t) (high : u^2+2*r*u*v+v^2=t^2) :
    IsSquare (1+(t/(1+r))^2) := by
  obtain ⟨U,pu,hu⟩ := project_offset he wn wu
  obtain ⟨V,pv,hv⟩ := project_offset he zn zv
  exact tangent_square_of_half circ.2.1 (projected_pair_rational_half pu pv hu hv circ.2.2 high)

def quartic (r : ℚ) : ℚ := 4*r^4-12*r^3-15*r^2+12*r+12

/-- Attach the half-angle square to any positive mixed witness with the
actual doubled corner and edge, allowing both offset signs. -/
theorem physical_mixed_positive_tangent_square {e : ℕ} {a b : ℤ} (he : 0<e)
    (w : Fin 4 → GaussianInt) (norm : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|)
    {i j : Fin 4} {A B r t : ℚ}
    (corner : |A|=|(directions a b i:ℚ)/(e:ℚ)^2|)
    (edge : |A+B|=|(directions a b j:ℚ)/(e:ℚ)^2|)
    (circ : CircleTest r t) (high : A^2+2*r*A*(A+B)+(A+B)^2=t^2)
    (square : IsSquare (quartic r)) :
    IsSquare (quartic r) ∧ IsSquare (1+(t/(1+r))^2) := by
  have eq (k : Fin 4) :
      |(offset (w k):ℚ)/(e:ℚ)^2|=|(directions a b k:ℚ)/(e:ℚ)^2| := by
    simp only [abs_div,← Int.cast_abs,fit]
  exact ⟨square, word_pair_tangent_square he (norm i) (norm j)
    (corner.trans (eq i).symm) (edge.trans (eq j).symm) circ high⟩

#print axioms projected_pair_rational_half
#print axioms negHighRight_rational_half
#print axioms physical_mixed_positive_tangent_square

end MagicSquareCenter.MixedPairHalf
