import MagicSquareResearch.ThreePrimeResidualAuditStageOne

/-! Strict corner height from the integer quotient and its forced fourth-power divisor. -/
namespace ThreePrimeResidual.AuditStageOne

private theorem gaussian_prime_of_norm {s : ℕ} (hs : s.Prime) {a : G} (na : normZ a=(s:ℤ)) :
    Prime a := by
  apply irreducible_iff_prime.mp
  rw [irreducible_iff]
  constructor
  · intro h
    have H := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) a).mpr h
    rw [← normZ_eq, na] at H
    exact hs.ne_one (by exact_mod_cast H)
  · intro x y e
    have H : (s:ℤ) = normZ x * normZ y := by rw [← na,e,normZ_mul]
    have aux (z : G) (u : IsUnit (normZ z)) : IsUnit z := by
      have n : 0≤normZ z := by unfold normZ; positivity
      have e : normZ z = 1 := by rcases Int.isUnit_iff.mp u with h|h <;> omega
      exact (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) z).mp (by rwa [← normZ_eq])
    exact ((Nat.prime_iff_prime_int.mp hs).irreducible.isUnit_or_isUnit H).imp (aux x) (aux y)

private theorem component_nontrivial {s : ℕ} (hs : s.Prime) : 1 < s^2 := by
  have := hs.two_le
  nlinarith

private theorem kill_pow {s : ℕ} {a : G} (P : Component s a) {n : ℕ} (hn : 2≤n) :
    P.f (a^n) = 0 := by
  have H : n = 2+(n-2) := by omega
  rw [H,pow_add,map_mul,map_pow,P.kill,zero_mul]

private theorem real_quotient {s n : ℕ} (hs : s.Prime) {a K : G} (na : normZ a=(s:ℤ))
    (P : Component s a) (reality : (((star a)^n)*K).im = 0) :
    ∃ k : ℤ, K=a^n*(k:G) := by
  let _ : Fact (1<s^2) := ⟨component_nontrivial hs⟩
  have pa := gaussian_prime_of_norm hs na
  have same : (star a)^n*K = star ((star a)^n*K) := by
    generalize (star a)^n*K=z at reality ⊢
    ext <;> simp [reality]
  have div : a^n ∣ K*(star a)^n := by
    refine ⟨star K,?_⟩
    rw [mul_comm K]
    simpa [star_mul,star_pow,mul_comm] using same
  have nd : ¬ a ∣ (star a)^n := by
    rintro ⟨y,hy⟩
    have u := P.other.pow n
    have E := congrArg P.f hy
    rw [map_pow,map_mul] at E
    rw [E] at u
    have fau := isUnit_of_mul_isUnit_left u
    exact (fau.pow 2).ne_zero P.kill
  obtain ⟨Y,hY⟩ := pa.pow_dvd_of_dvd_mul_right n nd div
  rw [hY] at same
  have C : ((star a)^n*a^n)*Y=((star a)^n*a^n)*star Y := by
    simpa only [star_mul,star_pow,star_star] using
      (calc
        ((star a)^n*a^n)*Y = (star a)^n*(a^n*Y) := by ring
        _ = star ((star a)^n*(a^n*Y)) := same
        _ = ((star a)^n*a^n)*star Y := by simp [star_mul,star_pow]; ring)
  have nonzero : (star a)^n*a^n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (star_ne_zero.mpr pa.ne_zero)) (pow_ne_zero _ pa.ne_zero)
  have Yreal := mul_left_cancel₀ nonzero C
  have yi := congrArg Zsqrtd.im Yreal
  have yi0 : Y.im=0 := by simp at yi; omega
  refine ⟨Y.re,?_⟩
  have E : (Y.re:G)=Y := by ext <;> simp [yi0]
  simpa only [E] using hY

private theorem cast_unit_not_div {s : ℕ} (hs : s.Prime) {z : ℤ}
    (unit : IsUnit (z : ZMod (s^2))) : ¬ (s:ℤ) ∣ z := by
  let _ : Fact (1<s^2) := ⟨component_nontrivial hs⟩
  rintro ⟨k,hk⟩
  have e : (z : ZMod (s^2)) = (s : ZMod (s^2))*(k : ZMod (s^2)) := by
    rw [hk,Int.cast_mul,Int.cast_natCast]
  rw [e] at unit
  have un := isUnit_of_mul_isUnit_left unit
  exact (un.pow 2).ne_zero (by rw [← Nat.cast_pow,ZMod.natCast_self])

private theorem real_gaussian (z : G) : z+star z=(2:G)*(z.re:G) := by
  ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem imag_gaussian (z : G) : z-star z=(2:G)*(⟨0,1⟩:G)*(z.im:G) := by
  ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem two_unit {s : ℕ} (hs : s.Prime) (so : s%2=1) :
    IsUnit (2 : ZMod (s^2)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (by decide) (a:=2)).2
  intro hd
  have := Nat.le_of_dvd (by decide : 0<2) hd
  have := hs.two_le
  omega

private theorem four_div_norm {s : ℕ} (hs : s.Prime) (so : s%2=1)
    (f : G →+* ZMod (s^2)) {u : G} (ku : f u = 0) (kv : f (star u)=0) :
    (s:ℤ)^4 ∣ normZ u := by
  let I : G := ⟨0,1⟩
  have Iunit := IsUnit.of_mul_eq_one (f (-I))
    (by simpa only [map_mul,map_one] using congrArg f (show I*(-I)=1 by decide))
  have hre := congrArg f (real_gaussian u)
  have him := congrArg f (imag_gaussian u)
  simp only [map_add,map_sub,map_mul,map_ofNat,map_intCast,ku,kv,add_zero,sub_zero] at hre him
  have re0 : (u.re : ZMod (s^2))=0 := (two_unit hs so).mul_right_inj.mp (by simpa using hre.symm)
  have im0 : (u.im : ZMod (s^2))=0 := ((two_unit hs so).mul Iunit).mul_right_inj.mp (by simpa [I] using him.symm)
  have hre' : (s:ℤ)^2 ∣ u.re := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp re0
  have him' : (s:ℤ)^2 ∣ u.im := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp im0
  simpa only [normZ,← pow_mul] using dvd_add (pow_dvd_pow_of_dvd hre' 2) (pow_dvd_pow_of_dvd him' 2)

private theorem norm_add_scaled (h t : G) (k : ℤ) :
    normZ (h+t*(k:G)) = normZ h + normZ t*k^2 + 2*(h*star t).re*k := by
  simp [normZ,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

/-- Here U is the half-sum of the oriented residual edge squares and V
their half-difference. Their common norm gives orthogonality and the
norm balance. H is the residual square of the other corner. -/
theorem corner_quotient_height {s n : ℕ} (hs : s.Prime) (so : s%2=1) (hn : 4≤n)
    {a U V H : G} (na : normZ a=(s:ℤ)) (P : Component s a)
    (hu : U ≠ 0) (unitH : IsUnit (P.f H))
    (orthogonal : U*star V+star U*V=0) (norms : normZ U+normZ V=normZ H)
    (hU : (s:ℤ)^2 ∣ (((star a)^n)*U).im)
    (rel : (((star a)^n)*(V-H)).im=0) :
    (s:ℤ)^(n+8) < 4*(normZ H) := by
  obtain ⟨k,hk⟩ := real_quotient hs na P rel
  let T := a^n
  have VK : V=H+T*(k:G) := by dsimp [T]; linear_combination hk
  have killed : P.f T=0 := kill_pow P (by omega)
  have Vunit : IsUnit (P.f V) := by simpa [VK,killed] using unitH
  let W := (star a)^n*U
  have wi : (W.im : ZMod (s^2))=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast hU)
  have killed' : P.f a ^ n = 0 := by simpa [T] using killed
  have wz : P.f (star W)=0 := by simp [W,star_mul,star_pow,killed']
  have w := congrArg P.f (imag_gaussian W)
  simp only [map_sub,map_mul,map_intCast,wz,sub_zero,wi,mul_zero] at w
  have u0 : P.f U=0 := (P.other.pow n).mul_right_inj.mp (by simpa [W] using w)
  have vo := congrArg P.f orthogonal
  simp only [map_add,map_mul,map_zero,u0,zero_mul,zero_add] at vo
  have u1 : P.f (star U)=0 := Vunit.mul_left_inj.mp (by simpa using vo)
  have hdiv := four_div_norm hs so P.f u0 u1
  have nT : normZ T=(s:ℤ)^n := by rw [show T=a^n from rfl,normZ_pow,na]
  have nTdiv : (s:ℤ)^4 ∣ normZ T := nT ▸ pow_dvd_pow _ hn
  have Z := congrArg P.f (real_gaussian (H*star T))
  simp only [map_add,map_mul,map_ofNat,map_intCast,star_mul,star_star,killed,zero_mul,add_zero] at Z
  have unit : IsUnit ((2*(H*star T).re : ℤ) : ZMod (s^2)) := by
    push_cast
    rw [← Z]
    apply unitH.mul
    simpa [T,star_pow] using P.other.pow n
  have coef := cast_unit_not_div hs unit
  have Hnorm := norm_add_scaled H T k
  rw [← VK] at Hnorm
  have e : 2*(H*star T).re*k = -(normZ U)-normZ T*k^2 := by
    linarith only [norms,Hnorm]
  have kd : (s:ℤ)^4 ∣ k := (Nat.prime_iff_prime_int.mp hs).pow_dvd_of_dvd_mul_left _ coef
    (e ▸ dvd_sub (dvd_neg.mpr hdiv) (dvd_mul_of_dvd_left nTdiv _))
  have nzU : 0 < normZ U := by
    rw [normZ_eq]
    exact GaussianInt.norm_pos.mpr hu
  have nzK : k≠0 := by
    intro z
    have e : V=H := by simp [VK,z]
    rw [e] at norms
    omega
  have kbound : (s:ℤ)^4≤|k| := Int.le_of_dvd (abs_pos.mpr nzK) (by rwa [dvd_abs])
  have sqbound := mul_self_le_mul_self (show (0:ℤ)≤(s:ℤ)^4 by positivity) kbound
  have nK : normZ (V-H)=(s:ℤ)^n*k^2 := by
    rw [hk,normZ_mul,nT,normZ_eq,Zsqrtd.norm_intCast,pow_two]
  have parallelogram : normZ (V-H)+normZ (V+H)=2*normZ V+2*normZ H := by
    simp [normZ]; ring
  have below : normZ (V-H)<4*normZ H := by
    have pos : 0≤normZ (V+H) := by unfold normZ; positivity
    linarith only [parallelogram,norms,nzU,pos]
  have sqbound' : (s:ℤ)^8≤k^2 := by
    simpa only [←pow_two,sq_abs,←pow_mul,Nat.reduceMul] using sqbound
  calc
    (s:ℤ)^(n+8) = (s:ℤ)^n*(s:ℤ)^8 := pow_add _ _ _
    _ ≤ (s:ℤ)^n*k^2 := mul_le_mul_of_nonneg_left sqbound' (by positivity)
    _ = normZ (V-H) := nK.symm
    _ < 4*normZ H := below

#print axioms corner_quotient_height
end ThreePrimeResidual.AuditStageOne
