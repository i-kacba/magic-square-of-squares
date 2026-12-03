import MagicSquareResearch.EFERungeCompositeIntegral

/-! Reduction of a primitive Gaussian phase at every divisor of its odd norm. -/
namespace ThreePrimeResidual.EFERunge

/-- This component is available at the square of the entire norm, or of any
chosen divisor. Neither primality nor a chosen factorization of the norm is needed. -/
theorem component_at_divisor {a : G} (prim : EFEComposite.Primitive a) (odd : Odd (normZ a))
    {s : ℕ} (dv : (s:ℤ) ∣ normZ a) : Nonempty (Component s a) := by
  let z := a^2
  obtain ⟨b,c,bez⟩ := Int.isCoprime_iff_nat_coprime.mpr (EFEComposite.primitive_pow prim odd 2)
  let R := ZMod (s^2)
  let X : R := z.re
  let Y : R := z.im
  have E : (b:R)*X+(c:R)*Y=1 := by
    have h := congrArg (Int.castRingHom R) bez
    simpa [R,X,Y,z,Int.cast_add,Int.cast_mul] using h
  have D : ((s^2:ℕ):ℤ) ∣ normZ z := by
    simpa [z,normZ_pow] using pow_dvd_pow_of_dvd dv 2
  have N : X^2+Y^2=0 := by
    simpa [X,Y,normZ] using (ZMod.intCast_zmod_eq_zero_iff_dvd (normZ z) (s^2)).mpr D
  let T : R := 2*b*c*X+((c:R)^2-(b:R)^2)*Y
  have inv : Y*T=1 := by
    dsimp only [T]
    linear_combination ((b:R)*X+(c:R)*Y+1)*E-(b:R)^2*N
  have yu : IsUnit Y := isUnit_iff_exists_inv.mpr ⟨T,inv⟩
  let I : R := -X*T
  have iy : I*Y= -X := by dsimp [I]; linear_combination -X*inv
  have ii : I*I= -1 := by
    apply (yu.pow 2).mul_left_inj.mp
    calc I*I*Y^2=(I*Y)^2 := by ring
         _= -1*Y^2 := by rw [iy]; linear_combination N
  let f : G →+* R := Zsqrtd.lift ⟨I,by simpa using ii⟩
  have kill : (f a)^2=0 := by
    rw [←map_pow]
    change X+Y*I=0
    linear_combination iy
  obtain ⟨u,v,B⟩ := primitive_conjugates_coprime prim odd
  have H := congrArg f B
  simp only [map_add,map_mul,map_one] at H
  have nil : IsNilpotent (f u*f a) := ⟨2,by rw [mul_pow,kill,mul_zero]⟩
  have unit : IsUnit (f v*f (star a)) := by
    rw [show f v*f (star a)=1-f u*f a by linear_combination H]
    exact nil.isUnit_one_sub
  exact ⟨⟨f,kill,isUnit_of_mul_isUnit_right unit⟩⟩

theorem units_at_coprime_norm {s : ℕ} {c : G} (f : G →+* ZMod (s^2))
    (cop : s.Coprime (normZ c).natAbs) : IsUnit (f c) ∧ IsUnit (f (star c)) := by
  have nonneg : 0 ≤ normZ c := by unfold normZ; positivity
  have u := (ZMod.isUnit_iff_coprime (normZ c).natAbs (s^2)).mpr (cop.symm.pow_right 2)
  have natval : ((normZ c).natAbs:ℤ)=normZ c := by rw [Int.natCast_natAbs,abs_of_nonneg nonneg]
  have n : ((normZ c):G)=c*star c := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have h := congrArg f n
  simp only [map_intCast,map_mul] at h
  have un : IsUnit (f c*f (star c)) := by
    rw [←h,←natval,Int.cast_natCast]
    exact u
  exact ⟨isUnit_of_mul_isUnit_left un,isUnit_of_mul_isUnit_right un⟩

/-- Every nontrivial primitive odd block supplies a split component for the
finite boundary sieve; coprimality with another block descends to this prime. -/
theorem exists_split_component {a : G} (A : EFEComposite.Primitive a) (ao : Odd (normZ a))
    (ag : 1<normZ a) : ∃ p : ℕ, p.Prime ∧ p%4=1 ∧ p∣(normZ a).natAbs ∧ Nonempty (Component p a) := by
  have val : ((normZ a).natAbs:ℤ)=normZ a := by rw [Int.natCast_natAbs,abs_of_pos (by omega)]
  have ne : (normZ a).natAbs≠1 := by omega
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ne
  have di : (p:ℤ) ∣ normZ a := by rw [←val]; exact_mod_cast dv
  obtain ⟨P⟩ := component_at_divisor A ao di
  have po : p%2=1 := by
    by_contra no
    have eq := hp.eq_two_or_odd.resolve_right (by simpa [Nat.odd_iff] using no)
    subst p
    obtain ⟨x,h⟩ := ao
    obtain ⟨y,k⟩ := di
    omega
  letI : Fact p.Prime := ⟨hp⟩
  let f : G →+* ZMod p := (ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p)).comp P.f
  let J : G := ⟨0,1⟩
  have e : f J ^ 2 = -1 := by rw [←map_pow,show J^2= -1 by decide,map_neg,map_one]
  have sq : IsSquare (-1:ZMod p) := ⟨f J,by simpa [pow_two] using e.symm⟩
  have := ZMod.exists_sq_eq_neg_one_iff.mp sq
  exact ⟨p,hp,by omega,dv,⟨P⟩⟩

#print axioms exists_split_component
#print axioms units_at_coprime_norm
#print axioms component_at_divisor
end ThreePrimeResidual.EFERunge
