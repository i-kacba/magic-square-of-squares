import MagicSquareResearch.ThreePrimeCommonDivisor
import MagicSquareResearch.ThreePrimePhysicalTriples

namespace ThreePrimeResidual.Physical

open MagicSquareCenter FullPrime

private def target (x y : ℤ) (o : Fin 4) : Fin 3 → ℤ :=
  if o=0 then ![y, -(x+y), x-y]
  else if o=1 then ![x,-(x+y),-(x-y)]
  else if o=2 then ![x,-y,-(x-y)]
  else ![x,y,-(x+y)]

private theorem target_abs (x y : ℤ) (o : Fin 4) (i : Fin 3) :
    |target x y o i|=|directions x y (retained o i)| := by
  fin_cases o <;> fin_cases i <;> simp [target,retained,directions] <;> simp only [abs_eq_max_neg] <;> omega

private theorem target_relation (x y : ℤ) (o : Fin 4) :
    (if decide (o.val<2) then target x y o 0 + target x y o 0 else target x y o 0) +
      target x y o 1 + target x y o 2=0 := by
  fin_cases o <;> simp [target] <;> ring

private theorem oriented {w g : G} {d E : ℤ}
    (eq : |offset w|=|d|) (nw : normZ w=E) (odd : Odd E)
    (divides : g ∣ w ∨ g ∣ star w) :
    ∃ Z : G, Z.im=d ∧ normZ Z=E^2 ∧ Odd Z.re ∧ g^2 ∣ Z := by
  have pick : ∃ v : G, |offset v|=|d| ∧ normZ v=E ∧ g∣v := by
    rcases divides with D|D
    · exact ⟨w,eq,nw,D⟩
    · refine ⟨star w,?_,(normZ_star _).trans nw,D⟩
      simpa only [offset,←star_pow,Zsqrtd.im_star,abs_neg] using eq
  obtain ⟨v,ed,N,D⟩ := pick
  have nn : normZ (v^2)=E^2 := by rw [normZ_pow,N]
  have od : Odd (v^2).re := by
    obtain ⟨l,h⟩ := odd
    refine ⟨l-v.im^2,?_⟩
    change v.re^2+v.im^2=E at N
    simp [sq,Zsqrtd.re_mul]
    linarith only [N,h]
  have dd := pow_dvd_pow_of_dvd D 2
  rcases abs_eq_abs.mp ed with plus|minus
  · exact ⟨v^2,plus,nn,od,dd⟩
  · refine ⟨-(v^2),by simpa only [offset,Zsqrtd.im_neg,neg_eq_iff_eq_neg] using minus,?_,?_,dvd_neg.mpr dd⟩
    · rw [normZ_eq,Zsqrtd.norm_neg,←normZ_eq,nn]
    · simpa only [Zsqrtd.re_neg,odd_neg] using od

/-- After deleting any one column, a common primitive divisor may be taken on
either conjugate independently in each of the three retained words. -/
theorem layout_common_factor {W : Fin 4 → G} {g : G} {E : ℤ}
    (prim : EFEComposite.Primitive g) (oddG : Odd (normZ g))
    (positive : 0<E) (oddE : Odd E) (norms : ∀ j, normZ (W j)=E)
    (nonzero : ∀ j, offset (W j)≠0)
    (layout : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (o : Fin 4) (divides : ∀ i, g∣W (retained o i) ∨ g∣star (W (retained o i))) :
    (normZ g)^2 < (if o.val<2 then 2 else 3)*E := by
  obtain ⟨x,y,hx,hy,hc,hd⟩ := layout
  have ab {u v : ℤ} (h : PM u v) : |u|=|v| := abs_eq_abs.mpr h
  have aligned (j : Fin 4) : |offset (W j)|=|directions x y j| := by
    fin_cases j
    · exact (ab hx).symm
    · exact (ab hy).symm
    · exact ab hc
    · exact ab hd
  have aux (i : Fin 3) := oriented ((aligned (retained o i)).trans (target_abs x y o i).symm)
    (norms _) oddE (divides i)
  choose Z D N O Gd using aux
  have real : (sum3 (decide (o.val<2)) (Z 0) (Z 1) (Z 2)).im=0 := by
    have H := target_relation x y o
    by_cases h : o.val<2 <;> simpa [sum3,h,Zsqrtd.im_add,D] using H
  have nz (i : Fin 3) : (Z i).im≠0 := by
    intro h
    have A := (aligned (retained o i)).trans (target_abs x y o i).symm
    rw [←D,h,abs_zero,abs_eq_zero] at A
    exact nonzero _ A
  have separate (weighted : decide (o.val<2)=true) : |(Z 1).im|≠|(Z 2).im| := by
    have xo : x≠0 := by intro h; exact nonzero 0 (abs_eq_zero.mp (by simpa [h] using (ab hx).symm))
    have yo : y≠0 := by intro h; exact nonzero 1 (abs_eq_zero.mp (by simpa [h] using (ab hy).symm))
    have edges : |x+y|≠|x-y| := by intro h; rcases abs_eq_abs.mp h with h|h <;> omega
    fin_cases o <;> simp_all [D,target] <;> simp only [abs_eq_max_neg] at * <;> omega
  have h := triple_norm_bound (EFEComposite.primitive_pow prim oddG 2)
    (by rw [normZ_pow]; exact oddG.pow) positive (N 0) (N 1) (N 2) (O 0) (O 1) (O 2)
    (nz 0) (nz 1) (nz 2) (Gd 0) (Gd 1) (Gd 2) _ separate real
  simpa only [normZ_pow,decide_eq_true_eq] using h

#print axioms layout_common_factor
end ThreePrimeResidual.Physical
