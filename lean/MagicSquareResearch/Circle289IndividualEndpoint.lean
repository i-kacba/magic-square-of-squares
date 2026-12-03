import MagicSquareResearch.Circle289IndividualClasses

/-! Projective reduction of the individual 240-corner fiber to four explicit elliptic curves. -/
namespace MagicSquareCircle289Individual
open MagicSquareCoupled

/-- Arithmetic endpoint certified separately by full 2-descent on four curves. -/
def TwistPoints : Prop :=
  ∀ (d x y : ℚ), (d= -1 ∨ d=119 ∨ d=161 ∨ d= -391) →
    y^2=x*(x-64*d)*(x-289*d) → y≠0 → d= -1 ∧ (x=136 ∨ x= -136)

private theorem quartic_point (known : TwistPoints) {d m n : ℚ}
    (which : d= -1 ∨ d=119 ∨ d=161 ∨ d= -391)
    (sq : IsSquare (d*leftQ m n)) (nz : leftQ m n≠0) : m=n ∨ m= -n := by
  obtain ⟨v,hv⟩ := sq.exists_sq
  have dn : d≠0 := by rcases which with H|H|H|H <;> rw [H] <;> norm_num
  have vn : v≠0 := by rintro rfl; simp [dn,nz] at hv
  have den : m-4*n≠0 := by
    intro eq
    exact nz (by unfold leftQ; rw [show m=4*n by linarith]; ring)
  let x := 136*d*(4*m-n)/(m-4*n)
  let y := 2040*d*v/(m-4*n)^2
  have eq : y^2=x*(x-64*d)*(x-289*d) := by
    dsimp [x,y]
    field_simp [den]
    unfold leftQ at hv
    linear_combination -4161600*hv
  have yn : y≠0 := by dsimp [y]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) dn) vn) (pow_ne_zero _ den)
  obtain ⟨md,hx⟩ := known d x y which eq yn
  subst d
  dsimp [x] at hx
  rcases hx with h|h
  · left; have := (div_eq_iff den).mp h; linarith
  · right; have := (div_eq_iff den).mp h; linarith

private theorem homogeneous_solution (known : TwistPoints) {m n : ℤ} (cop : IsCoprime m n)
    (nz : leftQ m n≠0) (nz' : rightQ m n≠0) (sq : IsSquare (leftQ m n*rightQ m n)) :
    m=0 ∨ n=0 ∨ m=n ∨ m= -n := by
  obtain ⟨d,hd,hc,he⟩ := signed_classes cop nz nz' sq
  have one (H : d= -1 ∨ d=119 ∨ d=161 ∨ d= -391) : m=n ∨ m= -n := by
    have dd : (d:ℚ)= -1 ∨ (d:ℚ)=119 ∨ (d:ℚ)=161 ∨ (d:ℚ)= -391 := by exact_mod_cast H
    obtain ⟨k,hk⟩ := hc.exists_sq
    have C : IsSquare ((d:ℚ)*leftQ (m:ℚ) (n:ℚ)) := by
      refine (isSquare_iff_exists_sq _).mpr ⟨(k:ℚ),?_⟩; unfold leftQ at *; exact_mod_cast hk
    have nn : leftQ (m:ℚ) (n:ℚ)≠0 := by unfold leftQ at *; exact_mod_cast nz
    exact_mod_cast quartic_point known dd C nn
  have two (H : -d= -1 ∨ -d=119 ∨ -d=161 ∨ -d= -391) : m=0 ∨ n=0 := by
    let u : ℤ := m+n
    let v : ℤ := n-m
    have id : leftQ u v= -rightQ m n := by unfold leftQ rightQ u v; ring
    have dd : (-(d:ℚ))= -1 ∨ (-(d:ℚ))=119 ∨ (-(d:ℚ))=161 ∨ (-(d:ℚ))= -391 := by exact_mod_cast H
    obtain ⟨k,hk⟩ := he.exists_sq
    have C : IsSquare (-(d:ℚ)*leftQ (u:ℚ) (v:ℚ)) := by
      refine (isSquare_iff_exists_sq _).mpr ⟨(k:ℚ),?_⟩
      have hh : -d*leftQ u v=k^2 := by rw [id,neg_mul_neg,hk]
      unfold leftQ at *; exact_mod_cast hh
    have nn : leftQ (u:ℚ) (v:ℚ)≠0 := by
      have hh : leftQ u v≠0 := by rw [id]; exact neg_ne_zero.mpr nz'
      unfold leftQ at *; exact_mod_cast hh
    have ee : u=v ∨ u= -v := by exact_mod_cast quartic_point known dd C nn
    dsimp [u,v] at ee
    omega
  have h : d= -1 ∨ d=119 ∨ d=161 ∨ d= -391 ∨ -d= -1 ∨ -d=119 ∨ -d=161 ∨ -d= -391 := by
    omega
  rcases h with h|h|h|h|h
  · exact Or.inr (Or.inr (one (Or.inl h)))
  · exact Or.inr (Or.inr (one (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (one (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (one (Or.inr (Or.inr (Or.inr h)))))
  · rcases two h with h|h <;> tauto

/-- One pair of individual corners suffices for the axis classification. -/
theorem axes_of_descent (known : TwistPoints) {z w : ℚ}
    (circle : z^2+w^2=1) (cornersW : corners (240*w/289)) : z=0 ∨ w=0 := by
  obtain ⟨t,wt⟩ := corner_parameter cornersW
  let m := t.num
  let n : ℤ := t.den
  have np : (n:ℚ)≠0 := by dsimp [n]; exact_mod_cast t.den_ne_zero
  have cp : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [m,n,Int.gcd] using t.reduced)
  have et : (m:ℚ)/(n:ℚ)=t := by simpa [m,n] using t.num_div_den
  have hwt : 60*w*((n:ℚ)^2+(m:ℚ)^2)^2=289*m*n*((m:ℚ)^2-(n:ℚ)^2) := by
    rw [←et] at wt; field_simp [np] at wt
    linear_combination wt
  have prodEq : leftQ (m:ℚ) (n:ℚ)*rightQ (m:ℚ) (n:ℚ)=(60*z*((n:ℚ)^2+(m:ℚ)^2)^2)^2 := by
    unfold leftQ rightQ
    linear_combination (60*w*((n:ℚ)^2+(m:ℚ)^2)^2+289*m*n*((m:ℚ)^2-(n:ℚ)^2))*hwt-
      3600*((n:ℚ)^2+(m:ℚ)^2)^4*circle
  have den : 0 < (n:ℚ)^2+(m:ℚ)^2 := by positivity
  have sq : IsSquare (leftQ m n*rightQ m n) := by
    apply Rat.isSquare_intCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨60*z*((n:ℚ)^2+(m:ℚ)^2)^2,?_⟩
    simpa [leftQ,rightQ] using prodEq
  by_cases zero : leftQ m n*rightQ m n=0
  · left
    have zero' : leftQ (m:ℚ) (n:ℚ)*rightQ (m:ℚ) (n:ℚ)=0 := by unfold leftQ rightQ at *; exact_mod_cast zero
    rw [zero',eq_comm,pow_eq_zero_iff (by decide : 2≠0)] at prodEq
    rcases mul_eq_zero.mp prodEq with e|e
    · exact (mul_eq_zero.mp e).resolve_left (by norm_num)
    · exact False.elim ((pow_ne_zero 2 den.ne') e)
  · right
    have ⟨an,bn⟩ := mul_ne_zero_iff.mp zero
    have e := homogeneous_solution known cp an bn sq
    have root : (289:ℚ)*m*n*((m:ℚ)^2-(n:ℚ)^2)=0 := by
      rcases e with e|e|e|e <;> rw [e] <;> push_cast <;> ring
    rw [root] at hwt
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hwt).resolve_right (pow_ne_zero _ den.ne'))).resolve_left (by norm_num)

/-- Exact projected rational locus of the individual 240/289 fiber. -/
theorem individual_locus_of_descent (known : TwistPoints) {z w : ℚ} (circle : z^2+w^2=1) :
    corners (240*w/289) ↔ z=0 ∨ w=0 := by
  refine ⟨axes_of_descent known circle,?_⟩
  rintro (zero|rfl)
  · have H : w^2=1 := by simpa [zero] using circle
    rcases sq_eq_one_iff.mp H with h|h <;> rw [h] <;> norm_num [corners]
  · norm_num [corners]

/-- The only full rational lifts are the two collision points. -/
theorem full_lifts_of_descent (known : TwistPoints) {z w : ℚ} (circle : z^2+w^2=1) :
    (corners (161*z/289) ∧ corners (240*w/289)) ↔ z=0 ∧ (w=1 ∨ w= -1) := by
  constructor
  · rintro ⟨hz,hw⟩
    rcases axes_of_descent known circle hw with zero|zero
    · exact ⟨zero,by rw [zero] at circle; rcases sq_eq_one_iff.mp (by simpa using circle : w^2=1) with h|h <;> tauto⟩
    · subst w
      have h : z^2=1 := by simpa using circle
      rcases sq_eq_one_iff.mp h with u|u <;> rw [u] at hz <;> norm_num [corners] at hz
  · rintro ⟨rfl,h|h⟩ <;> subst w <;> norm_num [corners]

#print axioms quartic_point
#print axioms axes_of_descent
#print axioms individual_locus_of_descent
#print axioms full_lifts_of_descent
end MagicSquareCircle289Individual
