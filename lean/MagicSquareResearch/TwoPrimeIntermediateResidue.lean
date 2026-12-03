import MagicSquareResearch.TwoPrimeCenterCorner

/-! The two coupled edge equations force an impossible residue modulo p². -/
namespace TwoPrimeCenter.Intermediate

open ThreePrimeResidual

theorem coupled_residue {p : ℕ} (pFloor : 5 ≤ p) (f : G →+* ZMod (p^2))
    {A B Cq Cp : G} {ε δ ν : ℤ}
    (eps : ε^2=1)
    (Ak : f A=0) (Au : IsUnit (f (star A)))
    (Bu : IsUnit (f B)) (Bu' : IsUnit (f (star B)))
    (Cp0 : f Cp=0) (Cp0' : f (star Cp)=0)
    (eqQ : Cq=B+(ε:G)*star B+(δ:G)*star A)
    (eqP : Cp=A+(ε:G)*star A+(ν:G)*star B)
    (N : normZ Cq=normZ B) (bound : |δ*ν|≤9) : False := by
  let a := f (star A)
  let b := f B
  let c := f (star B)
  let s : ZMod (p^2) := ε
  let d : ZMod (p^2) := δ
  let n : ZMod (p^2) := ν
  have sq : s^2=1 := by
    simpa only [s,Int.cast_pow,Int.cast_one] using congrArg (fun z : ℤ => (z:ZMod (p^2))) eps
  have E : s*a+n*c=0 := by
    have H := congrArg f eqP
    simpa only [s,a,n,c,Cp0,Ak,map_add,map_mul,map_intCast,zero_add] using H.symm
  have F : a+n*b=0 := by
    have H := congrArg (fun z : G => f (star z)) eqP
    simpa only [a,n,b,Cp0',Ak,star_add,star_mul,star_star,star_intCast,map_add,map_mul,
      map_intCast,zero_mul,mul_zero,add_zero,mul_comm] using H.symm
  have Ha : a=-n*b := by linear_combination F
  have nu : IsUnit n := by
    have H : n*b= -a := by linear_combination F
    exact isUnit_of_mul_isUnit_left (H ▸ Au.neg)
  have Hc : c=s*b := by
    apply nu.mul_left_cancel
    calc n*c = -s*a := by linear_combination E
         _ = n*(s*b) := by rw [Ha]; ring
  have L : f Cq=(2-d*n)*b := by
    rw [eqQ,map_add,map_add,map_mul,map_mul,map_intCast,map_intCast]
    change b+s*c+d*a=(2-d*n)*b
    rw [Hc,Ha]
    linear_combination b*sq
  have L' : f (star Cq)=2*s*b := by
    rw [eqQ]
    simp only [star_add,star_mul,star_star,star_intCast,map_add,map_mul,map_intCast,Ak,zero_mul,add_zero]
    change c+b*s=2*s*b
    rw [Hc]; ring
  have NN : f Cq*f (star Cq)=b*c := by
    have H : Cq*star Cq=B*star B := by rw [norm_product,norm_product,N]
    simpa only [b,c,map_mul] using congrArg f H
  rw [L,L',Hc] at NN
  have res : 2*(2-d*n)-1=0 := by
    apply (Bu.mul Bu').mul_right_cancel
    change (2*(2-d*n)-1)*(b*c)=0*(b*c)
    rw [Hc]
    linear_combination NN
  have R : ((2*δ*ν-3:ℤ):ZMod (p^2))=0 := by
    push_cast
    change 2*d*n-3=0
    linear_combination -res
  have dv' := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*δ*ν-3) (p^2)).mp R
  have dv : (p:ℤ)^2 ∣ 2*δ*ν-3 := by exact_mod_cast dv'
  have nz : 2*δ*ν-3≠0 := by
    rw [mul_assoc]
    omega
  have upper : |2*δ*ν-3|≤21 := by
    have H := abs_le.mp bound
    rw [mul_assoc]
    exact abs_le.mpr ⟨by omega,by omega⟩
  have lower := Int.le_of_dvd (abs_pos.mpr nz) (show (p:ℤ)^2∣|2*δ*ν-3| by rwa [dvd_abs])
  have pLow : (5:ℤ)≤p := by exact_mod_cast pFloor
  have pSq := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) pLow 2
  omega

#print axioms coupled_residue
end TwoPrimeCenter.Intermediate
