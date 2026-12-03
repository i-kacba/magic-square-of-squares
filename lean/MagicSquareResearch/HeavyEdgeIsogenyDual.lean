import MagicSquareResearch.HeavyEdgeIsogenyClasses

/-! Explicit halving on the split 2-isogenous model. -/
namespace MagicSquareCenter.HeavyEdgeIsogeny

private abbrev e : ℚ := -1
private abbrev f : ℚ := -33

private abbrev ModelCurve (x y : ℚ) : Prop := y^2=x*(x-e)*(x-f)

private theorem dual_iff {x y : ℚ} : OnDual x y ↔ ModelCurve x y := by
  norm_num [OnDual,ModelCurve,e,f]

def Split (x : ℚ) : Prop := 0<x ∧ IsSquare x ∧ IsSquare (x+1) ∧ IsSquare (x+33)
def dup (x : ℚ) := (x^2-33)^2/(4*x*(x+1)*(x+33))

private theorem dup_sub (x : ℚ) :
    dup x=(x^2-e*f)^2/(4*x*(x-e)*(x-f)) := by
  norm_num [dup,e,f]

/-- A square abscissa on the dual curve lifts to the original curve.
Its lift has square abscissa too, so both other factors are squares. -/
theorem split_of_square {x y : ℚ} (H : OnDual x y) (hx : x≠0) (S : IsSquare x) : Split x := by
  obtain ⟨s,hs⟩ := S.exists_sq
  have sn : s≠0 := fun h => hx (by simp [hs,h])
  have disc : (y/s)^2=(x+1)*(x+33) := by
    rw [div_pow,←hs]
    exact (div_eq_iff hx).mpr (by unfold OnDual at H; linear_combination H)
  let X := (x+17+y/s)/2
  have Q : X^2-(x+17)*X+64=0 := by
    dsimp [X]
    linear_combination disc/4
  have xn : X≠0 := by rintro h; norm_num [h] at Q
  have orig : OnOriginal X (s*X) := by
    unfold OnOriginal
    rw [mul_pow,←hs]
    linear_combination -X*Q
  obtain ⟨t,ht⟩ := (original_square xn orig).exists_sq
  have tn : t≠0 := fun h => xn (by simp [ht,h])
  have eq : x=X-17+64/X := by
    field_simp [xn]
    linear_combination -Q
  refine ⟨hs ▸ sq_pos_of_ne_zero sn, S, ?_, ?_⟩
  · refine (isSquare_iff_exists_sq _).mpr ⟨t-8/t,?_⟩
    rw [eq,ht]
    field_simp [tn]
    ring
  · refine (isSquare_iff_exists_sq _).mpr ⟨t+8/t,?_⟩
    rw [eq,ht]
    field_simp [tn]
    ring

private def movedX (x : ℚ) : Fin 4 → ℚ :=
  ![x,e*f/x,e*(x-f)/(x-e),f*(x-e)/(x-f)]
private def movedY (x y : ℚ) : Fin 4 → ℚ :=
  ![y,e*f*y/x^2,e*(e-f)*y/(x-e)^2,f*(f-e)*y/(x-f)^2]
private def coefficient : Fin 4 → ℤ :=
  ![1,33,-1,-33]
private def multiplier (x y : ℚ) : Fin 4 → ℚ :=
  ![1,1/x,(x-f)/y,(x-e)/y]

private theorem translations {x y : ℚ} (h : ModelCurve x y) (hy : y≠0) (i : Fin 4) :
    ModelCurve (movedX x i) (movedY x y i) ∧ movedY x y i≠0 ∧
    dup (movedX x i)=dup x ∧ movedX x i=(coefficient i:ℚ)*x*(multiplier x y i)^2 := by
  have hn : x*(x-e)*(x-f)≠0 := h ▸ pow_ne_zero _ hy
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  have he := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have hf := (mul_ne_zero_iff.mp hn).2
  have he' : x+1≠0 := by simpa [e] using he
  have hf' : x+33≠0 := by simpa [f] using hf
  have hh : y^2=x*(x+1)*(x+33) := dual_iff.mpr h
  have ym : movedY x y i≠0 := by
    fin_cases i <;> norm_num [movedY,e,f,hy,hx,he',hf']
  have hm : ModelCurve (movedX x i) (movedY x y i) := by
    fin_cases i <;> simp [ModelCurve,movedX,movedY,e,f,div_pow,mul_pow,hh] <;>
      field_simp [hx,he',hf'] <;> ring
  refine ⟨hm,ym,?_,?_⟩
  · have mn : movedX x i*(movedX x i-e)*(movedX x i-f)≠0 := hm ▸ pow_ne_zero _ ym
    rw [dup_sub,dup_sub]
    apply (div_eq_div_iff (by rw [show 4*movedX x i*(movedX x i-e)*(movedX x i-f)=
        4*(movedX x i*(movedX x i-e)*(movedX x i-f)) by ring]; exact mul_ne_zero (by norm_num) mn)
      (by rw [show 4*x*(x-e)*(x-f)=4*(x*(x-e)*(x-f)) by ring]; exact mul_ne_zero (by norm_num) hn)).mpr
    fin_cases i <;> simp [movedX,e,f] <;> field_simp [hx,he',hf'] <;> ring
  · fin_cases i <;> simp [movedX,multiplier,coefficient,div_pow,hh,e,f] <;>
      (field_simp [hx,hy,he',hf'] <;> ring)

/-- Translate a non-torsion affine point by a rational point of order
two to obtain a split point with the same doubled abscissa. -/
theorem split_representative {x y : ℚ} (H : OnDual x y) (hy : y≠0) :
    ∃ z, Split z ∧ dup z=dup x := by
  have h := dual_iff.mp H
  have hn : x*(x-e)*(x-f)≠0 := h ▸ pow_ne_zero _ hy
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  obtain ⟨d,t,D,T⟩ := dual_squareclass hx H
  have moved : ∃ i : Fin 4, ∃ k : ℤ, coefficient i*d=k^2 := by
    rcases D with rfl|rfl|rfl|rfl
    · exact ⟨0,1,by decide⟩
    · exact ⟨2,1,by decide⟩
    · exact ⟨1,33,by decide⟩
    · exact ⟨3,33,by decide⟩
  obtain ⟨i,k,K⟩ := moved
  obtain ⟨hm,ym,du,eq⟩ := translations h hy i
  have mn : movedX x i*(movedX x i-e)*(movedX x i-f)≠0 := hm ▸ pow_ne_zero _ ym
  have mz := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp mn).1).1
  have Kq : (coefficient i:ℚ)*(d:ℚ)=(k:ℚ)^2 := by exact_mod_cast K
  have sq : IsSquare (movedX x i) := (isSquare_iff_exists_sq _).mpr ⟨(k:ℚ)*t*multiplier x y i, by
    rw [eq,T,mul_pow,mul_pow,←Kq]
    ring⟩
  exact ⟨_,split_of_square (dual_iff.mpr hm) mz sq,du⟩

private theorem positive_root {x : ℚ} (pos : 0<x) (H : IsSquare x) : ∃ t : ℚ, 0<t ∧ x=t^2 := by
  obtain ⟨t,h⟩ := H.exists_sq
  exact ⟨|t|,abs_pos.mpr (fun z => pos.ne' (by simp [h,z])),by simpa using h⟩

/-- Halve and then translate to the split squareclass. -/
theorem split_halves {x : ℚ} (H : Split x) : ∃ z, Split z ∧ dup z=x := by
  obtain ⟨pos,S,R,T⟩ := H
  obtain ⟨s,sp,hs⟩ := positive_root pos S
  obtain ⟨r,rp,hr'⟩ := positive_root (by linarith : 0<x+1) R
  obtain ⟨t,tp,ht'⟩ := positive_root (by linarith : 0<x+33) T
  have hr : x-e=r^2 := by simpa [e] using hr'
  have ht : x-f=t^2 := by simpa [f] using ht'
  have he : e=s^2-r^2 := by linarith only [hs,hr]
  have hf : f=s^2-t^2 := by linarith only [hs,ht]
  let u := (s+r)*(s+t)
  let v := u*(r+t)
  have vn : v≠0 := by dsimp [v,u]; positivity
  have ue : u-e=(s+r)*(r+t) := by dsimp [u]; rw [he]; ring
  have uf : u-f=(s+t)*(r+t) := by dsimp [u]; rw [hf]; ring
  have oncurve : ModelCurve u v := by
    change v^2=u*(u-e)*(u-f)
    rw [ue,uf]
    dsimp [v,u]
    ring
  have nu : u^2-e*f=2*s*v := by dsimp [v,u]; rw [he,hf]; ring
  obtain ⟨z,hz,eq⟩ := split_representative (dual_iff.mpr oncurve) vn
  refine ⟨z,hz,eq.trans ?_⟩
  have den : 4*u*(u-e)*(u-f)=4*v^2 := by linear_combination -4*oncurve
  rw [dup_sub,nu,den,hs]
  field_simp [vn]
  ring

#print axioms split_of_square
#print axioms split_representative
#print axioms split_halves
end MagicSquareCenter.HeavyEdgeIsogeny
