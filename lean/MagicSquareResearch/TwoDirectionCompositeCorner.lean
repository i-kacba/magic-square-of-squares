import MagicSquareResearch.TwoDirectionCompositeBlock
import MagicSquareResearch.ThreePrimeLayoutContent

/-! The corner exclusion at any prime in a composite block. -/
namespace TwoDirectionComposite

open MagicSquareCenter ThreePrimeResidual ThreePrimeResidual.Physical

private theorem first_height (P Q : Block) {x y : ℤ}
    (fit : ∀ j, |offset (P.word j*Q.word j)|=|directions x y j|)
    (nz : ∀ j, directions x y j≠0) : P.size^2 < 3*Q.size^2 := by
  let W := fun j => P.word j*Q.word j
  let g := P.generator^2
  have posP := P.size_pos
  have posQ := Q.size_pos
  have normG : normZ g=P.size^2 := normZ_pow _ 2
  have normW (j : Fin 4) : normZ (W j)=P.size^2*Q.size^2 := by
    simp only [W,normZ_mul,P.norm_word,Q.norm_word,Block.size]
  have nozero (j : Fin 4) : offset (W j)≠0 := by
    intro h
    have H : |offset (W j)|=|directions x y j| := fit j
    rw [h,abs_zero] at H
    exact nz j (abs_eq_zero.mp H.symm)
  have layout : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)) := by
    refine ⟨x,y,?_,?_,?_,?_⟩
    · exact abs_eq_abs.mp (fit 0).symm
    · exact abs_eq_abs.mp (fit 1).symm
    · exact abs_eq_abs.mp (fit 2)
    · exact abs_eq_abs.mp (fit 3)
  have D (j : Fin 3) : g∣W (retained P.omitted j) ∨ g∣star (W (retained P.omitted j)) := by
    have reg := P.extreme _ (TwoPrimeCenter.retained_ne P.omitted j)
    dsimp only [W]
    rcases reg with l|r
    · left; rw [l]; exact dvd_mul_right _ _
    · right; rw [r,star_mul,star_star]; exact dvd_mul_left _ _
  have B := layout_common_factor (g:=g) (EFEComposite.primitive_pow P.primitive P.odd 2)
    (normG ▸ P.odd.pow : Odd (normZ g))
    (show 0<P.size^2*Q.size^2 by positivity)
    (P.odd.pow.mul Q.odd.pow) normW nozero layout P.omitted D
  rw [normG] at B
  have H := B.trans_le (mul_le_mul_of_nonneg_right
    (show (if P.omitted.val<2 then (2:ℤ) else 3)≤3 by split <;> decide)
    (show 0≤P.size^2*Q.size^2 by positivity))
  apply lt_of_mul_lt_mul_left (a:=P.size^2) _ (by positivity)
  nlinarith only [H]

private theorem im_double (z : G) : (2*z).im=2*z.im := by
  change (((2:ℤ):G)*z).im=_
  simp [Zsqrtd.im_mul]

private theorem corner_branch (P Q : Block)
    (cop : (normZ P.generator).natAbs.Coprime (normZ Q.generator).natAbs)
    {x y : ℤ} (fit : ∀ j, |offset (P.word j*Q.word j)|=|directions x y j|)
    (nz : ∀ j, directions x y j≠0)
    (distinct : Function.Injective (fun j => |directions x y j|))
    (flip : Bool) (om : P.omitted=(if flip then 1 else 0)) : False := by
  let j : Fin 4 := if flip then 0 else 1
  let u := if flip then y else x
  let v := if flip then x else y
  let W := P.word P.omitted*Q.word P.omitted
  let A := P.extremeSquare
  obtain ⟨p,hp,p4,pd,f,Ak,Au⟩ := P.extreme_component
  have qUnit : ¬(p:ℤ)∣Q.size := by
    intro h
    have dv : p∣(normZ Q.generator).natAbs := Int.natCast_dvd.mp h
    exact hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pd dv)
  have Tdiv : (p:G)^2∣W^2 := pow_dvd_pow_of_dvd
    (dvd_mul_of_dvd_left (P.exceptional_dvd p hp pd) _) 2
  have TF : |offset W|=|u| := (fit P.omitted).trans (by rw [om]; cases flip <;> simp [u,directions])
  have Tdata : ∃ T : G, T.im=u ∧ (p:G)^2∣T := by
    rcases abs_eq_abs.mp TF with h|h
    · exact ⟨W^2,h,Tdiv⟩
    · exact ⟨-(W^2),by simp only [Zsqrtd.im_neg,show (W^2).im = -u from h,neg_neg],
        dvd_neg.mpr Tdiv⟩
  obtain ⟨T,tI,tD⟩ := Tdata
  obtain ⟨D,dN,dI,_⟩ := align P Q j (d:=v) (by rw [om]; cases flip <;> decide)
    ((fit j).trans (by cases flip <;> simp [j,v,directions]))
  obtain ⟨E,eN,eI,_⟩ := align P Q 2 (d:=u+v) (by rw [om]; cases flip <;> decide)
    ((fit 2).trans (by cases flip <;> simp [u,v,directions,add_comm]))
  obtain ⟨F,fN,fI,_⟩ := align P Q 3 (d:=u-v) (by rw [om]; cases flip <;> decide)
    ((fit 3).trans (by cases flip <;> simp [u,v,directions,abs_sub_comm]))
  have first : (2*T-A*(E+F)).im=0 := by
    change (2*T-P.extremeSquare*(E+F)).im=0
    rw [mul_add,Zsqrtd.im_sub,Zsqrtd.im_add,im_double,tI,eI,fI]
    ring
  have second : (A*(2*D-(E-F))).im=0 := by
    change (P.extremeSquare*(2*D-(E-F))).im=0
    rw [show P.extremeSquare*(2*D-(E-F))=
      2*(P.extremeSquare*D)-(P.extremeSquare*E-P.extremeSquare*F) by ring]
    rw [Zsqrtd.im_sub,Zsqrtd.im_sub,im_double,dI,eI,fI]
    ring
  have sep : |(A*E).im|≠|(A*F).im| := by
    intro h
    apply (by decide : (2:Fin 4)≠3)
    apply distinct
    change |(P.extremeSquare*E).im|=|(P.extremeSquare*F).im| at h
    rw [eI,fI] at h
    cases flip <;> simpa [u,v,directions,add_comm,abs_sub_comm] using h
  have swap (t : Fin 4) : |offset (Q.word t*P.word t)|=|directions x y t| := by
    simpa only [mul_comm] using fit t
  have pOdd : p%2=1 := by omega
  have cA := Binary.cop_conj P.extreme_primitive
    (P.extreme_norm ▸ P.odd.pow : Odd (normZ A))
  exact TwoPrimeCenter.corner_excluded hp pOdd (TwoPrimeCenter.prime_floor hp p4) f
    P.size_pos Q.size_pos qUnit cA Ak Au (rational_square_zero f tD)
    (rational_square_zero f (TwoPrimeCenter.Intermediate.star_rational_dvd tD))
    P.extreme_norm dN eN fN first second sep (first_height Q P swap nz)

theorem exception_is_edge (P Q : Block)
    (cop : (normZ P.generator).natAbs.Coprime (normZ Q.generator).natAbs)
    {x y : ℤ} (fit : ∀ j, |offset (P.word j*Q.word j)|=|directions x y j|)
    (nz : ∀ j, directions x y j≠0)
    (distinct : Function.Injective (fun j => |directions x y j|)) : 2 ≤ P.omitted.val := by
  by_contra! h
  have H : P.omitted.val=0 ∨ P.omitted.val=1 := by omega
  rcases H with h0|h1
  · exact corner_branch P Q cop fit nz distinct false (Fin.ext h0)
  · exact corner_branch P Q cop fit nz distinct true (Fin.ext h1)

#print axioms exception_is_edge
end TwoDirectionComposite
