import MagicSquareResearch.Rank5544BridgeClasses

/-! Primitive lift to the full diagonal covers representing A, B and their product. -/

namespace MagicSquareRank5544

open MagicSquareCorner5544 MagicSquareCommonAbscissa

def classAB : Fin 3 → ℤ := ![849745,-8027591,-68255]
theorem product_class (i : Fin 3) :
    classA i * classB i = classAB i * ((![1,61,61] : Fin 3 → ℤ) i)^2 := by
  fin_cases i <;> decide +kernel

private def classes (d : ℕ) := if d=85 then classA else if d=9997 then classB else classAB
private def alternatives (d : ℕ) : ℤ × ℤ :=
  if d=85 then (511,43435) else if d=9997 then (-769769,-77) else (4268719,36295)
private def ds : List ℕ := [85,9997,849745]
private def signedK : List ℤ := kvals.flatMap fun (n : ℕ) => [(n:ℤ),-(n:ℤ)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem compatibility : ∀ d ∈ ds, ∀ k ∈ signedK, ∀ l ∈ lvals,
    IsSquare ((d:ℤ)*k*l) → (k = classes d 1 ∧ l = classes d 2) ∨
      (k = (alternatives d).1 ∧ l = (alternatives d).2) := by decide +kernel

private theorem int_of_squarefree_mul_square {d m : ℤ} {t : ℚ}
    (hd : Squarefree d) (eq : (d : ℚ) * t ^ 2 = (m : ℚ)) :
    ∃ n : ℤ, (n : ℚ) = t := by
  let D : ℤ := t.den
  have hD : 0 < D := by dsimp [D]; exact_mod_cast t.den_pos
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have frac : t = (t.num : ℚ) / (D : ℚ) := by simpa [D] using t.num_div_den.symm
  have cross := eq
  rw [frac] at cross
  field_simp at cross
  have intCross : d * t.num ^ 2 = m * D ^ 2 := by rw [mul_comm m]; exact_mod_cast cross
  have cp : IsCoprime t.num D := Int.isCoprime_iff_nat_coprime.mpr (by simpa [D] using t.reduced)
  have hdvd : D ^ 2 ∣ d := (cp.symm.pow_left.pow_right).dvd_of_dvd_mul_right ⟨m, by rw [intCross, mul_comm]⟩
  have unit : IsUnit D := hd D (by simpa only [pow_two] using hdvd)
  have one : t.den = 1 := by
    have hu := isUnit_iff_dvd_one.mp unit
    have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hu
    change (↑t.den : ℤ) ≤ 1 at bound
    have := t.den_pos
    omega
  exact ⟨t.num, (Rat.den_eq_one_iff _).mp one⟩


private def IntegralChart (d k l : ℤ) := ∃ r s v w : ℤ,
  IsCoprime r s ∧ s ≠ 0 ∧ r*v*w ≠ 0 ∧
  d*r^2-E1*s^2 = k*v^2 ∧ d*r^2-E2*s^2 = l*w^2

private theorem integral_chart {d k l : ℤ} {x y q v w : ℚ} (h : OnCurve x y) (hy : y ≠ 0)
    (sk : Squarefree k) (sl : Squarefree l) (hx : x=(d:ℚ)*q^2)
    (he : x-e=(k:ℚ)*v^2) (hf : x-f=(l:ℚ)*w^2) : IntegralChart d k l := by
  let s : ℤ := q.den
  let r := q.num
  have sp : 0 < s := by dsimp [s]; exact_mod_cast q.den_pos
  have sq : (s:ℚ) ≠ 0 := by positivity
  have rat : q = (r:ℚ)/s := by simpa [r,s] using q.num_div_den.symm
  have xx : x*(s:ℚ)^2 = (d:ℚ)*(r:ℚ)^2 := by rw [hx,rat]; field_simp
  have fac {a b : ℤ} {u : ℚ} (hb : Squarefree b) (hu : x-a = (b:ℚ)*u^2) :
      ∃ m : ℤ, (m:ℚ)=u*s ∧ d*r^2-a*s^2=b*m^2 := by
    have rr : (b:ℚ)*(u*s)^2 = ((d*r^2-a*s^2:ℤ):ℚ) := by
      push_cast
      linear_combination -(s:ℚ)^2*hu + xx
    obtain ⟨m,hm⟩ := int_of_squarefree_mul_square hb rr
    refine ⟨m,hm,?_⟩
    rw [←hm,←Int.cast_pow,←Int.cast_mul] at rr
    exact_mod_cast rr.symm
  obtain ⟨v',hv',ev⟩ := fac (a:=E1) sk he
  obtain ⟨w',hw',ew⟩ := fac (a:=E2) sl hf
  have pn : x*(x-e)*(x-f) ≠ 0 := h ▸ pow_ne_zero _ hy
  have x0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp pn).1).1
  have x1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp pn).1).2
  have x2 := (mul_ne_zero_iff.mp pn).2
  have r0 : r ≠ 0 := by
    intro hr
    exact x0 (by rw [hx,rat,hr]; simp)
  have vn : v ≠ 0 := fun eq => x1 (by simp [he,eq])
  have wn : w ≠ 0 := fun eq => x2 (by simp [hf,eq])
  have v0 : v' ≠ 0 := fun eq => mul_ne_zero vn sq (by simpa [eq] using hv'.symm)
  have w0 : w' ≠ 0 := fun eq => mul_ne_zero wn sq (by simpa [eq] using hw'.symm)
  exact ⟨r,s,v',w',Int.isCoprime_iff_nat_coprime.mpr (by simpa [r,s] using q.reduced),sp.ne',
    mul_ne_zero (mul_ne_zero r0 v0) w0,ev,ew⟩

private def admissible (d : ℕ) (r s : ZMod 121) : Prop :=
  (∃ v : ZMod 121, (d:ZMod 121)*r^2-(E1:ZMod 121)*s^2 = ((alternatives d).1:ZMod 121)*v^2) ∧
  (∃ w : ZMod 121, (d:ZMod 121)*r^2-(E2:ZMod 121)*s^2 = ((alternatives d).2:ZMod 121)*w^2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem check121 : ∀ d ∈ ds, ∀ x : ZMod 121, ¬admissible d x 1 ∧ ¬admissible d 1 x := by
  unfold admissible
  decide +kernel

private theorem reject_alt {d : ℕ} (hd : d ∈ ds) :
    ¬ IntegralChart d (alternatives d).1 (alternatives d).2 := by
  rintro ⟨r,s,v,w,cp,_,_,hv,hw⟩
  let R := ZMod 121
  have hv' : (d:R)*(r:R)^2-(E1:R)*(s:R)^2 = ((alternatives d).1:R)*(v:R)^2 := by
    simpa [R] using congrArg (fun n : ℤ => (n:R)) hv
  have hw' : (d:R)*(r:R)^2-(E2:R)*(s:R)^2 = ((alternatives d).2:R)*(w:R)^2 := by
    simpa [R] using congrArg (fun n : ℤ => (n:R)) hw
  have scale (u : R) : admissible d ((r:R)*u) ((s:R)*u) :=
    ⟨⟨(v:R)*u, by linear_combination u^2*hv'⟩,⟨(w:R)*u,by linear_combination u^2*hw'⟩⟩
  by_cases hs : (11:ℤ) ∣ s
  · have hr : ¬(11:ℤ) ∣ r := by
      intro hr
      have hh := isUnit_iff_dvd_one.mp (cp.isUnit_of_dvd' hr hs)
      norm_num at hh
    obtain ⟨u,eu⟩ := int_unit_prime_power (by decide : Nat.Prime 11) 2 hr
    have us : (r:R)*(↑u⁻¹:R)=1 := by rw [←eu]; exact Units.mul_inv u
    have h := scale (↑u⁻¹:R)
    rw [us] at h
    exact (check121 d hd _).2 h
  · obtain ⟨u,eu⟩ := int_unit_prime_power (by decide : Nat.Prime 11) 2 hs
    have us : (s:R)*(↑u⁻¹:R)=1 := by rw [←eu]; exact Units.mul_inv u
    have h := scale (↑u⁻¹:R)
    rw [us] at h
    exact (check121 d hd _).1 h

/-- A primitive projective point of a diagonal intersection. The fourth
coordinate and all three root coordinates are required to be nonzero. -/
def GlobalPoint (D : Fin 3 → ℤ) : Prop := ∃ (t : ℤ) (z : Fin 3 → ℤ),
  t ≠ 0 ∧ IsCoprime (z 0) t ∧ (∀ i, z i ≠ 0) ∧ coverEquations D (t^2) z

private theorem lift {d : ℕ} (hd : d ∈ ds) (ex : HasCover d) : GlobalPoint (classes d) := by
  have dn : d ≠ 0 := by rintro rfl; simp [ds] at hd
  obtain ⟨x,y,q,h,hy,hx⟩ := (cover_iff d dn).mp ex
  obtain ⟨k,l,km,lm,sk,sl,r,s,hr,hs⟩ := other_classes h hy
  have ks : k ∈ signedK := by
    apply List.mem_flatMap.mpr
    refine ⟨k.natAbs,km,?_⟩
    by_cases hk : 0 ≤ k
    · simp [Int.natAbs_of_nonneg hk]
    · simp [abs_of_neg (lt_of_not_ge hk)]
  have pn : x*(x-e)*(x-f) ≠ 0 := h ▸ pow_ne_zero _ hy
  have nq : q*r*s ≠ 0 := by
    rw [hr,hs,hx] at pn
    simp only [mul_ne_zero_iff,pow_ne_zero_iff (by decide : 2 ≠ 0)] at pn ⊢
    tauto
  have prod : IsSquare ((d:ℤ)*k*l) := by
    apply Rat.isSquare_intCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨y/(q*r*s),?_⟩
    push_cast
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ nq)).mpr
    change y^2 = x*(x-e)*(x-f) at h
    rw [hr,hs,hx] at h
    linear_combination -h
  have ic := integral_chart h hy sk sl hx hr hs
  rcases compatibility d hd k ks l lm prod with good | alt
  · obtain ⟨r',t,v,w,cp,tn,nz,e1,e2⟩ := ic
    have ed : classes d 0 = (d:ℤ) := (by decide +kernel : ∀ d ∈ ds, classes d 0 = (d:ℤ)) d hd
    refine ⟨t,![r',v,w],tn,cp,?_,?_⟩
    · simp only [mul_ne_zero_iff] at nz
      intro i
      fin_cases i
      · exact nz.1.1
      · exact nz.1.2
      · exact nz.2
    · rw [good.1] at e1
      rw [good.2] at e2
      change ((E1-E2)*t^2+classes d 1*v^2-classes d 2*w^2=0) ∧
        ((E2-0)*t^2+classes d 2*w^2-classes d 0*r'^2=0) ∧
        ((0-E1)*t^2+classes d 0*r'^2-classes d 1*v^2=0)
      rw [ed]
      exact ⟨by linear_combination e2-e1,by linear_combination -e2,by linear_combination e1⟩
  · rw [alt.1,alt.2] at ic
    exact (reject_alt hd ic).elim

/-- The projective obstruction on these three explicit intersections suffices
for RankInput, with all translations and the infinite descent discharged. -/
theorem rankInput_of_three (A : ¬GlobalPoint classA) (B : ¬GlobalPoint classB)
    (AB : ¬GlobalPoint classAB) : RankInput := by
  apply rankInput_iff_noCovers.mpr
  exact ⟨fun h => A (lift (d:=85) (by decide) h),
    fun h => B (lift (d:=9997) (by decide) h),
    fun h => AB (lift (d:=849745) (by decide) h)⟩

private theorem quartic_of_global {d : ℕ} (hd : d ∈ ds) (P : GlobalPoint (classes d)) : HasCover d := by
  obtain ⟨t,z,tn,_,nz,h⟩ := P
  have dt : classes d 0 = (d:ℤ) := (by decide +kernel : ∀ d ∈ ds, classes d 0 = (d:ℤ)) d hd
  have dsq : ∀ d ∈ ds, IsSquare (classes d 0 * classes d 1 * classes d 2) := by decide +kernel
  obtain ⟨m,hm⟩ := (dsq d hd).exists_sq
  have ne : m ≠ 0 := by
    have vals : ∀ d ∈ ds, classes d 0 * classes d 1 * classes d 2 ≠ 0 := by decide +kernel
    intro ez
    exact vals d hd (by simp [hm,ez])
  let D := classes d
  let u (i : Fin 3) : ℚ := (z i : ℚ)/t
  have tq : (t:ℚ) ≠ 0 := by exact_mod_cast tn
  have un (i : Fin 3) : u i ≠ 0 := div_ne_zero (by exact_mod_cast nz i) tq
  have e1 : (D 0:ℚ)*u 0^2-e = (D 1:ℚ)*u 1^2 := by
    have hh := h.2.2
    change (0-E1)*t^2+D 0*z 0^2-D 1*z 1^2=0 at hh
    dsimp only [u]
    field_simp
    have cast := congrArg (fun n : ℤ => (n:ℚ)) hh
    push_cast at cast
    norm_num [E1,e] at cast ⊢
    linear_combination cast
  have e2 : (D 0:ℚ)*u 0^2-f = (D 2:ℚ)*u 2^2 := by
    have hh := h.2.1
    change (E2-0)*t^2+D 2*z 2^2-D 0*z 0^2=0 at hh
    dsimp only [u]
    field_simp
    have cast := congrArg (fun n : ℤ => (n:ℚ)) hh
    push_cast at cast
    norm_num [E2,f] at cast ⊢
    linear_combination -cast
  have mq : (m:ℚ)^2 = (D 0:ℚ)*D 1*D 2 := by exact_mod_cast hm.symm
  have dn : d ≠ 0 := by rintro rfl; simp [ds] at hd
  apply (cover_iff d dn).mpr
  refine ⟨(D 0:ℚ)*u 0^2,(m:ℚ)*u 0*u 1*u 2,u 0,?_,?_,?_⟩
  · unfold OnCurve
    rw [e1,e2]
    simp only [mul_pow,mq]
    ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast ne) (un 0)) (un 1)) (un 2)
  · change ((classes d 0:ℤ):ℚ)*_ = _
    rw [dt,Int.cast_natCast]

theorem rankInput_iff_three : RankInput ↔
    ¬GlobalPoint classA ∧ ¬GlobalPoint classB ∧ ¬GlobalPoint classAB := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := rankInput_iff_noCovers.mp h
    exact ⟨fun p => a (quartic_of_global (d:=85) (by decide) p),
      fun p => b (quartic_of_global (d:=9997) (by decide) p),
      fun p => c (quartic_of_global (d:=849745) (by decide) p)⟩
  · rintro ⟨a,b,c⟩
    exact rankInput_of_three a b c

#print axioms product_class
#print axioms rankInput_of_three
#print axioms rankInput_iff_three

end MagicSquareRank5544

