import MagicSquareResearch.OneInteriorFourThreeGrid

/-! Block comparisons when both selected pairs have unit coefficients. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary

def withMiddle (P : G) (A : Fin 3 → G) (j : Fin 4) : G :=
  (A 1)^2*residualWord P A j

/-- Deleting the third column tests the balanced first-block position.
When the two extreme terms have unit coefficients the first block's
norm squared is smaller than the exceptional prime times the last norm. -/
theorem first_norm_lt {P : G} {A : Fin 3 → G}
    (blocks : Blocks A) (pPrim : EFEComposite.Primitive P)
    (pOdd : Odd (normZ P)) (pBig : 1<normZ P)
    (pCop : ∀ i, (normZ P).natAbs.Coprime (normZ (A i)).natAbs)
    (x y : Bool) (z : ℤ)
    (rel : signI x*offset (withMiddle P A 0)+signI y*offset (withMiddle P A 1)+
      z*offset (withMiddle P A 3)=0) : (normZ (A 0))^2<normZ P*normZ (A 2) := by
  let C := P*A 2
  let u := P^3*star P*(A 2*star (A 2))
  let v := P^4*(A 2)^2
  let w := (star P)^4*(star (A 2))^2
  have E₀ : withMiddle P A 0=(A 1)^2*(A 0)^2*u := by
    change (A 1)^2*(P^3*star P*(A 0)^2*(A 2*star (A 2)))=_
    unfold u
    ring
  have E₁ : withMiddle P A 1=(A 1)^2*(A 0)^2*v := by
    change (A 1)^2*(P^4*(A 0)^2*(A 2)^2)=_
    unfold v
    ring
  have E₃ : withMiddle P A 3=(A 1)^2*(A 0*star (A 0))*w := by
    change (A 1)^2*((star P)^4*(A 0*star (A 0))*(star (A 2))^2)=_
    unfold w
    ring
  rw [E₀,E₁,E₃] at rel
  have ba : IsCoprime (star (A 0)) (A 1) := cop_gauss (by rw [normZ_star]; exact blocks.cop 0 1 (by decide))
  have bb := (cop_conj (blocks.primitive 0) (blocks.odd 0)).symm
  have d := local_cancellation (ba.pow_right (n:=2)) bb rel
  have P₀ : IsCoprime (star (A 0)) P := cop_gauss (by rw [normZ_star]; exact (pCop 0).symm)
  have C₀ : IsCoprime (star (A 0)) (A 2) := cop_gauss (by rw [normZ_star]; exact blocks.cop 0 2 (by decide))
  have C₁ : IsCoprime (star (A 0)) (star (A 2)) :=
    cop_gauss (by rw [normZ_star,normZ_star]; exact blocks.cop 0 2 (by decide))
  have P₁ : IsCoprime (star (A 0)) (star P) := cop_gauss (by rw [normZ_star,normZ_star]; exact (pCop 0).symm)
  have U : u=P^2*part C 1 := by
    change P^3*star P*(A 2*star (A 2))=P^2*(C*star C)
    unfold C
    rw [star_mul]
    ring
  have V : v=P^2*part C 2 := by
    change P^4*(A 2)^2=P^2*C^2
    unfold C
    ring
  have d' : (star (A 0))^2∣(signI x:G)*(part C 1)^2+(signI y:G)*(part C 2)^2 := by
    have cp : IsCoprime ((star (A 0))^2) (P^4) := P₀.pow_left.pow_right
    apply cp.dvd_of_dvd_mul_left
    convert d using 1
    rw [U,V]
    ring
  have CPrim := EFEComposite.primitive_mul pPrim (blocks.primitive 2) (pCop 2)
  have COdd : Odd (normZ C) := by rw [show normZ C=normZ P*normZ (A 2) from normZ_mul ..]; exact pOdd.mul (blocks.odd 2)
  have CBig : 1<normZ C := by
    rw [show normZ C=normZ P*normZ (A 2) from normZ_mul ..]
    nlinarith only [pBig,blocks.big 2,mul_nonneg (sub_nonneg.mpr pBig.le) (sub_nonneg.mpr (blocks.big 2).le)]
  have gprim := EFEComposite.primitive_pow (side_primitive (blocks.primitive 0) false)
    (by simpa only [side_norm] using blocks.odd 0) 2
  have H := compare_digits (g:=(star (A 0))^2) (T:=normZ (A 0))
    (zero_lt_one.trans (blocks.big 0)) (blocks.odd 0) gprim (by rw [normZ_pow,normZ_star])
    CPrim COdd CBig (P₀.mul_right C₀).pow_left
    (by rw [star_mul]; exact (C₁.mul_right P₁).pow_left)
    false x y (by decide : (1:Digit)≠2) (by simpa only [Bool.false_eq_true,if_false,mul_one] using d')
  simpa [C,normZ_mul] using H

/-- Deleting the fourth column gives an opposite extreme pair at the
last block. The recovered comparison uses the actual first block and
two powers of the exceptional prime. -/
theorem last_norm_lt {P : G} {A : Fin 3 → G}
    (blocks : Blocks A) (pPrim : EFEComposite.Primitive P)
    (pOdd : Odd (normZ P)) (pBig : 1<normZ P)
    (pCop : ∀ i, (normZ P).natAbs.Coprime (normZ (A i)).natAbs)
    (x y : Bool) (z : ℤ)
    (rel : signI x*offset (withMiddle P A 1)+signI y*offset (withMiddle P A 2)+
      z*offset (withMiddle P A 0)=0) : normZ (A 2)<(normZ P)^2*normZ (A 0) := by
  let C := P^2*A 0
  let w := P^3*star P*(A 0)^2
  have E₁ : withMiddle P A 1=(A 1)^2*(A 2)^2*part C 2 := by
    change (A 1)^2*(P^4*(A 0)^2*(A 2)^2)=(A 1)^2*(A 2)^2*C^2
    unfold C
    ring
  have E₂ : withMiddle P A 2=(A 1)^2*(A 2)^2*part C 0 := by
    change (A 1)^2*((star P)^4*(star (A 0))^2*(A 2)^2)=(A 1)^2*(A 2)^2*(star C)^2
    unfold C
    simp only [star_mul,star_pow]
    ring
  have E₀ : withMiddle P A 0=(A 1)^2*(A 2*star (A 2))*w := by
    change (A 1)^2*(P^3*star P*(A 0)^2*(A 2*star (A 2)))=_
    unfold w
    ring
  rw [E₁,E₂,E₀] at rel
  have ba : IsCoprime (star (A 2)) (A 1) := cop_gauss (by rw [normZ_star]; exact blocks.cop 2 1 (by decide))
  have bb := (cop_conj (blocks.primitive 2) (blocks.odd 2)).symm
  have d := local_cancellation (ba.pow_right (n:=2)) bb rel
  have P₀ : IsCoprime (star (A 2)) P := cop_gauss (by rw [normZ_star]; exact (pCop 2).symm)
  have C₀ : IsCoprime (star (A 2)) (A 0) := cop_gauss (by rw [normZ_star]; exact blocks.cop 2 0 (by decide))
  have C₁ : IsCoprime (star (A 2)) (star (A 0)) :=
    cop_gauss (by rw [normZ_star,normZ_star]; exact blocks.cop 2 0 (by decide))
  have P₁ : IsCoprime (star (A 2)) (star P) := cop_gauss (by rw [normZ_star,normZ_star]; exact (pCop 2).symm)
  have n : normZ C=(normZ P)^2*normZ (A 0) := by unfold C; rw [normZ_mul,normZ_pow]
  have CPrim := EFEComposite.primitive_mul (EFEComposite.primitive_pow pPrim pOdd 2)
    (blocks.primitive 0) (by rw [normZ_pow,Int.natAbs_pow]; exact (pCop 0).pow_left 2)
  have COdd : Odd (normZ C) := by rw [n]; exact pOdd.pow.mul (blocks.odd 0)
  have CBig : 1<normZ C := by
    rw [n]
    have Q : 1<(normZ P)^2 := by nlinarith only [pBig,mul_nonneg (sub_nonneg.mpr pBig.le) (sub_nonneg.mpr pBig.le)]
    nlinarith only [Q,blocks.big 0,mul_nonneg (sub_nonneg.mpr Q.le) (sub_nonneg.mpr (blocks.big 0).le)]
  have gprim := EFEComposite.primitive_pow (side_primitive (blocks.primitive 2) false)
    (by simpa only [side_norm] using blocks.odd 2) 2
  have H := compare_digits (g:=(star (A 2))^2) (T:=normZ (A 2))
    (zero_lt_one.trans (blocks.big 2)) (blocks.odd 2) gprim (by rw [normZ_pow,normZ_star])
    CPrim COdd CBig (P₀.pow_right.mul_right C₀).pow_left
    (by rw [star_mul,star_pow]
        exact (C₁.mul_right P₁.pow_right).pow_left)
    false x y (by decide : (2:Digit)≠0) (by simpa only [Bool.false_eq_true,if_false,mul_one] using d)
  have E : (normZ (A 2))^2<(normZ C)^2 := by simpa using H
  have F : normZ (A 2)<normZ C := lt_of_pow_lt_pow_left₀ 2 (by have := blocks.big 2; omega) E
  simpa only [n] using F


private abbrev axisPair (i j k : Fin 4) : Prop :=
  (i.val<2 → j.val<2 ∨ k.val<2) ∧ (j.val<2 → i.val<2 ∨ k.val<2)

private def xCoeff (i : Fin 4) : ℤ := ![1,0,1,1] i
private def yCoeff (i : Fin 4) : ℤ := ![0,1,1,-1] i
private def thirdCoeff (d : Bool) : ℤ := if d then 2 else 1

set_option maxRecDepth 8192 in
private theorem cut_table : ∀ i j k : Fin 4, i≠j → i≠k → j≠k → axisPair i j k →
    ∃ x y z d : Bool,
      signI x*xCoeff i+signI y*xCoeff j+signI z*thirdCoeff d*xCoeff k=0 ∧
      signI x*yCoeff i+signI y*yCoeff j+signI z*thirdCoeff d*yCoeff k=0 := by
  decide +kernel

private theorem cuts_of_fit {w : Fin 4 → G} {a b : ℤ}
    (fit : ∀ j, |offset (w j)|=|MagicSquareCenter.directions a b j|)
    {i j k : Fin 4} (ij : i≠j) (ik : i≠k) (jk : j≠k) (good : axisPair i j k) :
    ∃ (x y : Bool) (z : ℤ), signI x*offset (w i)+signI y*offset (w j)+z*offset (w k)=0 := by
  obtain ⟨x,y,z,d,H,K⟩ := cut_table i j k ij ik jk good
  have E (l : Fin 4) : MagicSquareCenter.directions a b l=xCoeff l*a+yCoeff l*b := by
    fin_cases l <;> simp [MagicSquareCenter.directions,xCoeff,yCoeff]
    ring
  have signs (l : Fin 4) (q : Bool) : ∃ t : Bool,
      signI t*offset (w l)=signI q*MagicSquareCenter.directions a b l := by
    rcases abs_eq_abs.mp (fit l) with h|h
    · exact ⟨q,by rw [h]⟩
    · exact ⟨!q,by cases q <;> simp [signI,h]⟩
  obtain ⟨x',X⟩ := signs i x
  obtain ⟨y',Y⟩ := signs j y
  obtain ⟨z',Z⟩ := signs k z
  rw [E] at X Y Z
  exact ⟨x',y',signI z'*thirdCoeff d,by linear_combination X+Y+thirdCoeff d*Z+a*H+b*K⟩

private theorem good_pairs : ∀ i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    i.val<2 → 2≤k.val → axisPair i j l ∧ axisPair j k i := by
  intro i j k l ij ik il jk jl kl hi hk
  simp only [axisPair] at *
  omega

/-- If the strict column is one corner and the third canonical column is
an edge, both comparisons have unit extreme coefficients. The other
two block norms then have explicit bounds in terms of the exceptional prime. -/
theorem corner_height_of_fit {P : G} {A : Fin 3 → G} {a b : ℤ}
    (blocks : Blocks A) (pPrim : EFEComposite.Primitive P)
    (pOdd : Odd (normZ P)) (pBig : 1<normZ P)
    (pCop : ∀ i, (normZ P).natAbs.Coprime (normZ (A i)).natAbs)
    (σ : Equiv.Perm (Fin 4))
    (fit : ∀ j, |offset (word P A (σ j))|=|MagicSquareCenter.directions a b j|)
    (corner : (σ.symm 0).val<2) (edge : 2≤(σ.symm 2).val) :
    normZ (A 0)<(normZ P)^3 ∧ normZ (A 2)<(normZ P)^5 := by
  let w (j : Fin 4) := withMiddle P A (σ j)
  have wf (j : Fin 4) : |offset (w j)|=|MagicSquareCenter.directions a b j| := by
    change |offset ((A 1)^2*residualWord P A (σ j))|=_
    rw [←middle_factor]
    by_cases h : (σ j).val<2
    · rw [if_pos h]
      exact fit j
    · rw [if_neg h]
      simpa only [offset,←star_pow,Zsqrtd.im_star,abs_neg] using fit j
  have J {i j : Fin 4} (h : i≠j) : σ.symm i≠σ.symm j := σ.symm.injective.ne h
  have ⟨L,R⟩ := good_pairs (σ.symm 0) (σ.symm 1) (σ.symm 2) (σ.symm 3)
    (J (by decide)) (J (by decide)) (J (by decide)) (J (by decide)) (J (by decide)) (J (by decide)) corner edge
  obtain ⟨x,y,z,U⟩ := cuts_of_fit wf (J (by decide)) (J (by decide)) (J (by decide)) L
  obtain ⟨x',y',z',V⟩ := cuts_of_fit wf (J (by decide)) (J (by decide)) (J (by decide)) R
  simp only [w,σ.apply_symm_apply] at U V
  have A₀ := first_norm_lt blocks pPrim pOdd pBig pCop x y z U
  have A₂ := last_norm_lt blocks pPrim pOdd pBig pCop x' y' z' V
  have pos : 0<normZ P := zero_lt_one.trans pBig
  have aPos : 0<normZ (A 0) := zero_lt_one.trans (blocks.big 0)
  have aCap : normZ (A 0)<(normZ P)^3 := by
    apply (mul_lt_mul_iff_right₀ aPos).mp
    calc
      normZ (A 0)*normZ (A 0) < normZ P*normZ (A 2) := by simpa only [pow_two] using A₀
      _ < normZ P*((normZ P)^2*normZ (A 0)) := mul_lt_mul_of_pos_left A₂ pos
      _ = normZ (A 0)*(normZ P)^3 := by ring
  refine ⟨aCap,A₂.trans ?_⟩
  calc
    (normZ P)^2*normZ (A 0)<(normZ P)^2*(normZ P)^3 := mul_lt_mul_of_pos_left aCap (sq_pos_of_pos pos)
    _ = (normZ P)^5 := by ring

/-- The selected corner placements are bounded for each fixed exceptional
prime. The height bound follows from the actual center factorization. -/
theorem center_height_of_fit {P : G} {A : Fin 3 → G} {a b e : ℤ}
    (blocks : Blocks A) (pPrim : EFEComposite.Primitive P)
    (pOdd : Odd (normZ P)) (pBig : 1<normZ P)
    (pCop : ∀ i, (normZ P).natAbs.Coprime (normZ (A i)).natAbs)
    (σ : Equiv.Perm (Fin 4))
    (fit : ∀ j, |offset (word P A (σ j))|=|MagicSquareCenter.directions a b j|)
    (corner : (σ.symm 0).val<2) (edge : 2≤(σ.symm 2).val)
    (center : e=(normZ P)^2*total A) : e<2*(normZ P)^20 := by
  obtain ⟨ha,hc⟩ := corner_height_of_fit blocks pPrim pOdd pBig pCop σ fit corner edge
  have pp : 0<normZ P := zero_lt_one.trans pBig
  have ap : 0<normZ (A 0) := zero_lt_one.trans (blocks.big 0)
  have cp : 0<normZ (A 2) := zero_lt_one.trans (blocks.big 2)
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := grouped_recovery pp blocks σ fit
  let N := withoutMiddle P A
  have Npos : 0<N := mul_pos (mul_pos (sq_pos_of_pos pp) ap) cp
  have Ncap : N<(normZ P)^10 := by
    unfold N withoutMiddle
    calc
      (normZ P)^2*normZ (A 0)*normZ (A 2) <
          (normZ P)^2*(normZ P)^3*normZ (A 2) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ha (sq_pos_of_pos pp)) cp
      _ < (normZ P)^2*(normZ P)^3*(normZ P)^5 :=
        mul_lt_mul_of_pos_left hc (mul_pos (sq_pos_of_pos pp) (pow_pos pp 3))
      _ = (normZ P)^10 := by ring
  have bCap : normZ (A 1)<2*N := by
    apply lt_of_pow_lt_pow_left₀ 4 (show 0≤2*N by positivity)
    refine hb.trans_lt ?_
    rw [mul_pow]
    norm_num
    linarith only [pow_pos Npos 4]
  have eEq : e=normZ (A 1)*N := by
    rw [center]
    unfold N withoutMiddle total
    ring
  rw [eEq]
  calc
    normZ (A 1)*N < (2*N)*N := mul_lt_mul_of_pos_right bCap Npos
    _ = 2*N^2 := by ring
    _ < 2*(normZ P)^20 := by
      have Q := mul_pos (sub_pos.mpr Ncap) (add_pos (pow_pos pp 10) Npos)
      have E : (normZ P)^20=((normZ P)^10)^2 := by ring
      rw [E]
      nlinarith only [Q]

#print axioms first_norm_lt
#print axioms last_norm_lt
#print axioms corner_height_of_fit
#print axioms center_height_of_fit
end MagicSquareCenter.OneInteriorFourThree

