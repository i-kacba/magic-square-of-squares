import MagicSquareResearch.ThreePrimeSharedEdgeExtreme

/-! Exact board signs and a finite reduction when all three primes are
interior at the same edge. -/
namespace ThreePrimeResidual.SharedEdge.JointInterior
open MagicSquareCenter
open Physical (retained)
open ThreePrimeResidual.SharedEdge.Balanced (Sign sign_mul)

def retainedSum (e : Fin 3 → ℤ) (B : Fin 3 → G) : G :=
  (e 0:G)*B 0+(e 1:G)*B 1-(e 2:G)*B 2

def sharedDifference (e : Fin 3 → ℤ) (B : Fin 3 → G) : G :=
  (e 0:G)*B 0-(e 1:G)*B 1

def primitiveFactor (L : G) : ℕ := Nat.gcd L.re.natAbs L.im.natAbs

private theorem abs_signed {a b : ℤ} (h : |a|=|b|) :
    ∃ e : ℤ, Sign e ∧ b=e*a := by
  rcases abs_eq_abs.mp h with h|h
  · exact ⟨1,Or.inl rfl,by simpa using h.symm⟩
  · exact ⟨-1,Or.inr rfl,by rw [h]; ring⟩

private theorem odd_sign {e : ℤ} (S : Sign e) : Odd e := by
  rcases S with rfl|rfl
  · exact odd_one
  · exact odd_one.neg

private theorem board_directions {s : Fin 4} (hs : 2 ≤ s.val) (x y : ℤ) :
    ∃ k : ℤ, Sign k ∧ directions x y (retained s 0)=x ∧ directions x y (retained s 1)=y ∧
      directions x y (retained s 2)=x+k*y ∧ directions x y s=x-k*y := by
  fin_cases s
  · norm_num at hs
  · norm_num at hs
  · exact ⟨-1,Or.inr rfl,by simp [retained,directions,sub_eq_add_neg]⟩
  · exact ⟨1,Or.inl rfl,by simp [retained,directions]⟩

/-- The signs in the two integer equations work at every modulus that
annihilates the exceptional edge. -/
theorem signed_board {s : Fin 4} (hs : 2 ≤ s.val) {x y : ℤ} {W : Fin 3 → ℤ}
    (fit : ∀ i, |W i|=|directions x y (retained s i)|) :
    ∃ e : Fin 3 → ℤ, (∀ i, Sign (e i)) ∧
      e 0*W 0+e 1*W 1-e 2*W 2=0 ∧ e 0*W 0-e 1*W 1=directions x y s ∧
      ∀ m : ℕ, (m:ℤ)∣directions x y s → ∀ i,
        (W i:ZMod m)=(e i:ZMod m)*(coefficient i:ZMod m)*(x:ZMod m) := by
  obtain ⟨k,K,D0,D1,D2,Ds⟩ := board_directions hs x y
  choose h H E using fun i => abs_signed (fit i)
  let e : Fin 3 → ℤ := ![h 0,k*h 1,h 2]
  have S (i : Fin 3) : Sign (e i) := by
    fin_cases i
    · exact H 0
    · exact sign_mul K (H 1)
    · exact H 2
  have E0 : e 0*W 0=x := (E 0).symm.trans D0
  have E1 : e 1*W 1=k*y := by
    change (k*h 1)*W 1=k*y
    rw [mul_assoc,←E 1,D1]
  have E2 : e 2*W 2=x+k*y := (E 2).symm.trans D2
  refine ⟨e,S,by rw [E0,E1,E2]; ring,by rw [E0,E1,Ds],fun m D i=>?_⟩
  have L : (x:ZMod m)-(k:ZMod m)*(y:ZMod m)=0 := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D
    rwa [Ds,Int.cast_sub,Int.cast_mul] at z
  have F (j : Fin 3) : (e j:ZMod m)*(W j:ZMod m)=(coefficient j:ZMod m)*(x:ZMod m) := by
    have L' := sub_eq_zero.mp L
    fin_cases j
    · have R := congrArg (Int.castRingHom (ZMod m)) E0
      change (e 0:ZMod m)*(W 0:ZMod m)=(coefficient 0:ZMod m)*(x:ZMod m)
      simpa only [map_mul,Int.coe_castRingHom,show coefficient 0=1 by decide,Int.cast_one,one_mul] using R
    · have R := congrArg (Int.castRingHom (ZMod m)) E1
      simp only [map_mul,Int.coe_castRingHom] at R
      change (e 1:ZMod m)*(W 1:ZMod m)=(coefficient 1:ZMod m)*(x:ZMod m)
      simpa only [←L',show coefficient 1=1 by decide,Int.cast_one,one_mul] using R
    · have R := congrArg (Int.castRingHom (ZMod m)) E2
      simp only [map_add,map_mul,Int.coe_castRingHom,←L'] at R
      change (e 2:ZMod m)*(W 2:ZMod m)=(coefficient 2:ZMod m)*(x:ZMod m)
      simpa only [show coefficient 2=2 by decide,Int.cast_ofNat,two_mul] using R
  have J := F i
  rcases S i with t|t
  · rw [t] at J ⊢
    simpa only [Int.cast_one,one_mul] using J
  · rw [t,Int.cast_neg,Int.cast_one,neg_one_mul] at J
    rw [t,Int.cast_neg,Int.cast_one,neg_one_mul]
    linear_combination -J

private theorem plane_factor {C B : G} (nz : C.re≠0)
    (cop : EFEComposite.Primitive C) (axis : (B*C).im=0) :
    ∃ k : ℤ, B=(k:G)*star C := by
  rw [Zsqrtd.im_mul] at axis
  have E : C.re∣C.im*B.re := ⟨-B.im,by linear_combination axis⟩
  have cop' : Int.gcd C.re C.im=1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_nat_coprime.mpr cop)
  obtain ⟨k,K⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one E cop'
  have I : B.im=k*(-C.im) := by
    apply mul_left_cancel₀ nz
    rw [K] at axis
    linear_combination axis
  exact ⟨k,by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul,K,I,mul_comm]⟩

private theorem scale_im (k : ℤ) (Z : G) : ((k:G)*Z).im=k*Z.im := by simp [Zsqrtd.im_mul]

private theorem scale_re (k : ℤ) (Z : G) : ((k:G)*Z).re=k*Z.re := by simp [Zsqrtd.re_mul]

private theorem exact_factor {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {R L : G} (NR : normZ R=r) (O : Odd L.re) (H : (L*R^4).im=0) :
    ∃ k : ℤ, k≠0 ∧ L=(k:G)*star (R^4) ∧ primitiveFactor L=k.natAbs ∧
      normZ L=k^2*(r:ℤ)^4 := by
  have cop := FullPrime.primitive_gaussian_power hr ro NR 4
  obtain ⟨k,K⟩ := plane_factor (SharedCornerBalanced.prime_axes hr ro NR (by decide : 0<4)).1 cop H
  refine ⟨k,?_,K,?_,?_⟩
  · intro z
    have R0 : L.re=0 := by simp [K,z]
    rw [R0] at O
    simpa using O
  · rw [primitiveFactor,K,scale_re,scale_im,Zsqrtd.re_star,Zsqrtd.im_star,
      Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_neg,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]
  · rw [K,normZ_mul,normZ_star,normZ_pow,NR]
    simp [normZ]

/-- The other edge equation removes the integer multiple of the simple
prime power and leaves a relation solely on the two depth-two generators. -/
theorem exact_reduction {r : ℕ} (hr : r.Prime) (ro : r%2=1) {R X : G} (NR : normZ R=r)
    {B : Fin 3 → G} (O : ∀ i, Odd (B i).re) {e : Fin 3 → ℤ} (S : ∀ i, Sign (e i))
    {d m : ℤ}
    (retained : e 0*(B 0*R^4).im+e 1*(B 1*R^4).im-e 2*(B 2*R^4).im=0)
    (shared : e 0*(B 0*R^4).im-e 1*(B 1*R^4).im=d)
    (F : |d|=|m*(r:ℤ)^2*X.im|) :
    let L := retainedSum e B
    let M := sharedDifference e B
    primitiveFactor L≠0 ∧ normZ L=(primitiveFactor L:ℤ)^2*(r:ℤ)^4 ∧
      ((M*star L).im)^2 = m^2*normZ L*X.im^2 := by
  dsimp only
  let L := retainedSum e B
  let M := sharedDifference e B
  have E₀ : (L*R^4).im=0 := by
    change (retainedSum e B*R^4).im=0
    simpa only [retainedSum,sub_mul,add_mul,mul_assoc,Zsqrtd.im_sub,Zsqrtd.im_add,scale_im] using retained
  have E₁ : (M*R^4).im=d := by
    change (sharedDifference e B*R^4).im=d
    simpa only [sharedDifference,sub_mul,mul_assoc,Zsqrtd.im_sub,scale_im] using shared
  have OL : Odd L.re := by
    change Odd (retainedSum e B).re
    simp only [retainedSum,Zsqrtd.re_add,Zsqrtd.re_sub,scale_re]
    exact (((odd_sign (S 0)).mul (O 0)).add_odd ((odd_sign (S 1)).mul (O 1))).sub_odd
      ((odd_sign (S 2)).mul (O 2))
  obtain ⟨k,k0,K,GCD,N⟩ := exact_factor hr ro NR OL E₀
  change primitiveFactor L≠0 ∧ normZ L=(primitiveFactor L:ℤ)^2*(r:ℤ)^4 ∧ _
  refine ⟨by rw [GCD]; exact Int.natAbs_ne_zero.mpr k0,?_,?_⟩
  · rw [GCD,Int.natCast_natAbs,sq_abs]
    exact N
  · have H : (M*star L).im=k*d := by
      rw [K,star_mul,star_star,star_intCast]
      rw [show M*(R^4*(k:G))=(k:G)*(M*R^4) by ring,scale_im,E₁]
    have J : d^2=(m*(r:ℤ)^2*X.im)^2 := by
      rcases abs_eq_abs.mp F with h|h <;> simp only [h,neg_sq]
    change ((M*star L).im)^2=_
    rw [H,mul_pow,J,N]
    ring

/-- In the two-corner conjugate configuration with equal corrected signs,
a shared word from the conjugate pair would give an odd multiple equal to
an even one after canceling its nonzero imaginary coordinate. -/
theorem conjugate_difference_excluded {E d : ℤ} (o : Odd E) {X C : G}
    (I : X.im≠0) {e : ℤ}
    (H : e*(X^2*C).im-e*((star X)^2*C).im=d)
    (F : |d|=|E*X.im|) : False := by
  have A : (X^2*C).im-((star X)^2*C).im=4*X.re*X.im*C.re := by
    simp only [pow_two,Zsqrtd.im_mul,Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star]
    ring
  have B : d=X.im*(4*e*X.re*C.re) := by linear_combination -H+e*A
  rcases abs_eq_abs.mp F with f|f
  · rw [B,mul_comm E] at f
    have h := mul_left_cancel₀ I f
    obtain ⟨k,K⟩ := o
    rw [←h] at K
    have b : 4*e*X.re*C.re=2*(2*e*X.re*C.re) := by ring
    omega
  · rw [B,←neg_mul,mul_comm (-E)] at f
    have h := mul_left_cancel₀ I f
    obtain ⟨k,K⟩ := o
    have N : E=-(4*e*X.re*C.re) := by linarith only [h]
    rw [N] at K
    have b : 4*e*X.re*C.re=2*(2*e*X.re*C.re) := by ring
    omega

#print axioms signed_board
#print axioms exact_reduction
#print axioms conjugate_difference_excluded
end ThreePrimeResidual.SharedEdge.JointInterior

