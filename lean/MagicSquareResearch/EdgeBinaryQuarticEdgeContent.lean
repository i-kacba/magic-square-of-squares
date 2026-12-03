import MagicSquareResearch.ThreePrimeBinaryComparison

/-! Integer content and Gaussian norm in the two edge relations. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open ThreePrimeResidual

private theorem norm_cast (z : G) : (normZ z : G) = z * star z := by
  rw [normZ_eq, Zsqrtd.norm_eq_mul_conj]

/-- At the balanced edge, norm equality supplies the second conjugate
factor. An integer divisor of the imaginary part yields an integer
divisor of the quotient after removing the shared Gaussian square. -/
theorem equal_norm_sum_content {g x y : G}
    (conj : IsCoprime g (star g)) (unit : IsCoprime (star g) x)
    (norms : normZ x = normZ y) (imag : normZ g ∣ (g^2*(x+y)).im) :
    (normZ g : G) ∣ x+y := by
  let z := g^2*(x+y)
  let I : G := ⟨0,1⟩
  have gstar : star g ∣ star z := ⟨star g * star (x+y), by simp [z, star_mul, pow_two, mul_assoc]; ring⟩
  have delta : z-star z = (2:G)*(z.im:G)*I := by
    ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul,two_mul]
  have gnorm : star g ∣ (normZ g : G) := by rw [norm_cast]; exact dvd_mul_left _ _
  have gimag : star g ∣ (z.im : G) := by
    obtain ⟨n, hn⟩ := imag
    rw [hn,Int.cast_mul]
    exact dvd_mul_of_dvd_left gnorm _
  have gdelta : star g ∣ z-star z := by
    rw [delta]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right gimag _) _
  have gz : star g ∣ z := by simpa only [sub_add_cancel] using dvd_add gdelta gstar
  have plus : star g ∣ x+y := (conj.symm.pow_right (n:=2)).dvd_of_dvd_mul_left gz
  have E : x*(star x+star y)=(x+y)*star y := by
    have H := congrArg (fun n : ℤ => (n:G)) norms
    rw [norm_cast,norm_cast] at H
    linear_combination H
  have lhs : star g ∣ x*(star x+star y) := E ▸ dvd_mul_of_dvd_left plus (star y)
  have both : g ∣ x+y := by
    obtain ⟨q,hq⟩ := unit.dvd_of_dvd_mul_left lhs
    refine ⟨star q,?_⟩
    simpa only [star_add,star_mul,star_star,mul_comm] using congrArg star hq
  rw [norm_cast]
  exact conj.mul_dvd both plus

/-- If the retained triple has imaginary sum zero, a primitive Gaussian
square contributes its full norm to the resulting real integer. -/
theorem retained_real_content {g X Y V : G}
    (primitive : EFEComposite.Primitive g) (odd : Odd (normZ g))
    (dx : g^2∣X) (dy : g^2∣Y) (dv : g^2∣V) (relation : (X-Y-V).im=0) :
    (normZ g)^2 ∣ (X-Y-V).re := by
  have real : ((X-Y-V).re : G)=X-Y-V := by ext <;> simp [relation]
  have div : g^2 ∣ ((X-Y-V).re : G) := real ▸ dvd_sub (dvd_sub dx dy) dv
  rw [← normZ_pow]
  exact Physical.primitive_norm_dvd_integer (EFEComposite.primitive_pow primitive odd 2) div

/-- Distinct absolute physical offsets exclude equal or conjugate phases,
including the signs arising when the squared words are reoriented. -/
theorem distinct_offset_phases {X Y : G} (h : |X.im| ≠ |Y.im|) :
    X ≠ Y ∧ X ≠ -Y ∧ X ≠ star Y ∧ X ≠ -star Y := by
  have neq (z : G) (hz : |z.im| = |Y.im|) : X ≠ z :=
    fun eq => h (eq ▸ hz)
  exact ⟨neq _ rfl, neq _ (by simp), neq _ (by simp), neq _ (by simp)⟩

/-- The extra scalar content strengthens the norm bound to twice the
common norm of the original unsquared words. -/
theorem balanced_edge_pair_bound {g x y : G} {E : ℤ} (pos : 0<E)
    (conj : IsCoprime g (star g)) (unit : IsCoprime (star g) x)
    (norms : normZ x = normZ y) (hnx : normZ (g^2*x)=E^2)
    (hny : normZ (g^2*y)=E^2)
    (distinct : |(g^2*x).im| ≠ |(g^2*y).im|)
    (imag : normZ g ∣ (g^2*(x+y)).im) :
    (normZ g)^2 < 2*E := by
  let X := g^2*x
  let Y := g^2*y
  obtain ⟨neq,opp,_,_⟩ := distinct_offset_phases distinct
  have np : X+Y≠0 := by intro z; exact opp (eq_neg_of_add_eq_zero_left z)
  have nm : X-Y≠0 := sub_ne_zero.mpr neq
  have norm_pos {w : G} (h : w ≠ 0) : 0 < normZ w := by
    by_contra! hle
    have xr : w.re = 0 := by nlinarith [sq_nonneg w.im, show w.re^2+w.im^2 ≤ 0 from hle]
    have xi : w.im = 0 := by nlinarith [sq_nonneg w.re, show w.re^2+w.im^2 ≤ 0 from hle]
    apply h
    ext <;> simp [xr,xi]
  have sum : normZ (X+Y) + normZ (X-Y) = 2*normZ X + 2*normZ Y := by
    simp [normZ]
    ring
  obtain ⟨q,hq⟩ := equal_norm_sum_content conj unit norms imag
  have eq : X+Y = (g^2*(normZ g:G))*q := by dsimp [X,Y]; rw [←mul_add,hq]; ring
  have dn : (normZ g)^4 ∣ normZ (X+Y) := by
    refine ⟨normZ q,?_⟩
    have scalar (k : ℤ) : normZ (k:G)=k^2 := by
      simp only [normZ,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_pow (by decide : 2≠0),add_zero]
    rw [eq,normZ_mul,normZ_mul,normZ_pow,scalar]
    ring
  have lower := Int.le_of_dvd (norm_pos np) dn
  have cap : (normZ g)^4 < (2*E)^2 := by
    have hd := norm_pos nm
    change normZ X=E^2 at hnx
    change normZ Y=E^2 at hny
    nlinarith
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (normZ g)^2+2*E by positivity)]

#print axioms balanced_edge_pair_bound
#print axioms equal_norm_sum_content
#print axioms retained_real_content
#print axioms distinct_offset_phases

end MagicSquareCenter.EdgeBinaryQuartic
