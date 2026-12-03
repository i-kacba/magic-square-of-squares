import MagicSquareResearch.ThreePrimePhysicalContent
import MagicSquareResearch.EFECompositePrimitive

/-! Common Gaussian divisors of the two kinds of triple in a magic square. -/
namespace ThreePrimeResidual.Physical

/-- A primitive Gaussian divisor of a rational integer contributes its
entire norm, even when that norm has several prime factors. -/
theorem primitive_norm_dvd_integer {w : G} (prim : EFEComposite.Primitive w)
    {h : ℤ} (divides : w ∣ (h:G)) : normZ w ∣ h := by
  obtain ⟨v,hv⟩ := divides
  have E : (h:G)*star w = ((normZ w:G))*v := by
    rw [normZ_eq,Zsqrtd.norm_eq_mul_conj,hv]
    ring
  have x := congrArg Zsqrtd.re E
  have y := congrArg Zsqrtd.im E
  simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
    Zsqrtd.re_star,Zsqrtd.im_star,zero_mul,mul_zero,sub_zero,add_zero,zero_add] at x y
  have bez := Int.gcd_eq_gcd_ab w.re w.im
  have co : Int.gcd w.re w.im=1 := prim
  rw [co] at bez
  refine ⟨v.re * Int.gcdA w.re w.im - v.im * Int.gcdB w.re w.im,?_⟩
  linear_combination h * bez + Int.gcdA w.re w.im * x - Int.gcdB w.re w.im * y

/-- The inputs are the three independently oriented signed squared words.
Their imaginary parts obey the selected physical triple relation. The
weighted triple has even real sum, so an odd common norm gains a factor two. -/
theorem triple_norm_bound {g X Y Z : G} {E : ℤ} (prim : EFEComposite.Primitive g)
    (oddG : Odd (normZ g)) (positive : 0<E)
    (xn : normZ X=E^2) (yn : normZ Y=E^2) (zn : normZ Z=E^2)
    (xo : Odd X.re) (yo : Odd Y.re) (zo : Odd Z.re)
    (xi : X.im ≠ 0) (yi : Y.im ≠ 0) (zi : Z.im ≠ 0)
    (gx : g ∣ X) (gy : g ∣ Y) (gz : g ∣ Z)
    (twice : Bool) (sep : twice=true → |Y.im|≠|Z.im|) (real : (sum3 twice X Y Z).im=0) :
    normZ g < (if twice then 2 else 3)*E := by
  let H := sum3 twice X Y Z
  have nz : H.re≠0 := by
    cases twice
    · obtain ⟨i,hi⟩ := xo
      obtain ⟨j,hj⟩ := yo
      obtain ⟨k,hk⟩ := zo
      simp [H,sum3,Zsqrtd.re_add]
      omega
    · exact (sum_bounds positive xn yn zn xo yo zo (sep rfl) true real).1
  have hdiv : g ∣ H := by
    cases twice
    · exact dvd_add (dvd_add gx gy) gz
    · exact dvd_add (dvd_add (dvd_add gx gx) gy) gz
  have hr : (H.re:G)=H := by ext <;> simp [H,real]
  have divides := primitive_norm_dvd_integer prim (h:=H.re) (by rwa [hr])
  have coord {W : G} (n : normZ W=E^2) (ne : W.im≠0) : -E<W.re ∧ W.re<E := by
    change W.re^2+W.im^2=E^2 at n
    have pos := sq_pos_of_ne_zero ne
    constructor <;> nlinarith
  have x := coord xn xi
  have y := coord yn yi
  have z := coord zn zi
  have cap : |H.re| < (if twice then 4 else 3)*E := by
    cases twice <;> simp [H,sum3,Zsqrtd.re_add,abs_lt] <;> omega
  have pos := abs_pos.mpr nz
  cases twice
  · have le := Int.le_of_dvd pos (show normZ g ∣ |H.re| by rwa [dvd_abs])
    simpa using lt_of_le_of_lt le cap
  · obtain ⟨k,hk⟩ := divides
    have even : Even H.re := by
      obtain ⟨j,hj⟩ := yo
      obtain ⟨l,hl⟩ := zo
      refine ⟨X.re+j+l+1,?_⟩
      simp only [H,sum3,if_true,Zsqrtd.re_add]
      omega
    have ek : Even k := by
      rw [hk] at even
      by_contra no
      exact (Int.not_even_iff_odd.mpr (oddG.mul (Int.not_even_iff_odd.mp no))) even
    obtain ⟨l,el⟩ := ek
    have d2 : 2*normZ g ∣ H.re := ⟨l,by rw [hk,el]; ring⟩
    have le := Int.le_of_dvd pos (show 2*normZ g ∣ |H.re| by rwa [dvd_abs])
    simp only [if_true] at cap ⊢
    omega

#print axioms primitive_norm_dvd_integer
#print axioms triple_norm_bound
end ThreePrimeResidual.Physical
