import MagicSquareResearch.ThreePrimeCubedContentCoupledDeep
import MagicSquareResearch.WitnessResidualFourBlock

/-! Strip the entirely extreme row from both integral equations and take
their determinant. Two profiles in the largest one-star class are below. -/
namespace ThreePrimeResidual.CubedContent.SingleStar
open MagicSquareCenter StageTwo Physical FullPrime
open Physical.Binary (signI)
open Physical.Binary.ThreeBlock
open Physical.Binary.FourPrime.AllUnit (area signedG)
open MagicSquareCenter.Witness.ResidualFourBlock (errors determinant determinant_needed)

def cross (B : Fin 4 → G) : G :=
  (errors B).1*star (errors B).2-(errors B).2*star (errors B).1

theorem signed_cross {W V : Fin 4 → G} {C : G} (C0 : C≠0)
    (L : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (project : ∀ j, |(C*V j).im|=|offset (W j)|) :
    ∃ t : Fin 4 → Bool, cross (fun j => signedG (t j) (V j))=0 := by
  obtain ⟨σ,H⟩ := Coupled.signed_layout L
  let d := Coupled.signedOffsets W σ
  have axes (j : Fin 4) : d j=directions (d 0) (d 1) j := by
    fin_cases j
    · rfl
    · rfl
    · exact H.1
    · exact H.2
  have h (j : Fin 4) : ∃ t : Bool, (C*signedG t (V j)).im=directions (d 0) (d 1) j := by
    rw [←axes j]
    have P : |(C*V j).im|=|d j| := by
      cases S : σ j <;> simpa [d,Coupled.signedOffsets,signI,S] using project j
    rcases abs_eq_abs.mp P with E|E
    · exact ⟨true,by simpa [signedG] using E⟩
    · exact ⟨false,by simp [signedG,mul_neg,Zsqrtd.im_neg,E]⟩
  choose t ht using h
  let B j := signedG (t j) (V j)
  have D := determinant_needed (B:=B) C0 ht
  change area (errors B).1 (errors B).2=0 at D
  refine ⟨t,?_⟩
  change cross B=0
  unfold cross
  generalize (errors B).1=X at D ⊢
  generalize (errors B).2=Y at D ⊢
  unfold area at D
  ext
  · simp [Zsqrtd.re_sub,Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star]
    ring
  · simp [Zsqrtd.im_sub,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star]
    linear_combination -2*D

theorem corner_face {m : ℕ} (f : G →+* ZMod m) {V : Fin 4 → G}
    (σ : Fin 4 → Bool) (C : cross (fun j => signedG (σ j) (V j))=0)
    (v0 : f (V 0)=0) (w0 : f (star (V 0))=0)
    (w1 : f (star (V 1))=0) (w2 : f (star (V 2))=0)
    (w3 : IsUnit (f (star (V 3)))) : PM (f (V 1)) (f (V 2)) := by
  let B j := signedG (σ j) (V j)
  have rd (j : Fin 4) (h : f (V j)=0) : f (B j)=0 := by
    cases t : σ j <;> simp [B,signedG,t,h]
  have cd (j : Fin 4) (h : f (star (V j))=0) : f (star (B j))=0 := by
    cases t : σ j <;> simp [B,signedG,t,star_neg,h]
  have u : IsUnit (f (star (B 3))) := by
    cases t : σ 3
    · simpa [B,signedG,t,star_neg] using w3.neg
    · simpa [B,signedG,t] using w3
  have E := congrArg f C
  change f (cross B)=f 0 at E
  have P : (f (B 2)-f (B 1))*f (star (B 3))=0 := by
    simpa [cross,errors,star_sub,star_add,rd 0 v0,cd 0 w0,cd 1 w1,cd 2 w2] using E
  have Q : f (B 2)=f (B 1) := sub_eq_zero.mp (u.mul_left_inj.mp (by simpa using P))
  cases s : σ 1 <;> cases t : σ 2 <;> unfold PM <;>
    simp [B,signedG,s,t] at Q ⊢ <;> grind

theorem coordinates_four {p : ℕ} (hp : p.Prime) (po : p % 2=1)
    (f : G →+* ZMod ((p^2)^2)) {z : G} (H : PM (f z) (f (star z))) :
    (↑((p^2)^2):ℤ) ∣ z.re ∨ (↑((p^2)^2):ℤ) ∣ z.im := by
  have two : IsUnit (2:ZMod ((p^2)^2)) := by
    rw [←pow_mul,show (2*2:ℕ)=4 by decide]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d:=4) (a:=2) (by decide)).mpr (by
      intro h
      have := Nat.le_of_dvd (by decide : 0<2) h
      have := hp.two_le
      omega)
  let J : G := ⟨0,1⟩
  have ji : IsUnit (f J) := IsUnit.of_mul_eq_one (f (-J))
    (by simpa only [map_mul,map_one] using congrArg f (show J*(-J)=1 by decide))
  rcases H with h|h
  · right
    have e : z-star z=(2:G)*J*(z.im:ℤ) := by
      ext <;> simp [J,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    have F := congrArg f e
    simp only [map_sub,map_mul,map_ofNat,map_intCast,h,sub_self] at F
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      ((two.mul ji).mul_right_inj.mp (by simpa using F.symm))
  · left
    have e : z+star z=(2:G)*(z.re:ℤ) := by
      ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    have F := congrArg f e
    simp only [map_add,map_mul,map_ofNat,map_intCast,h,neg_add_cancel] at F
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (two.mul_right_inj.mp (by simpa using F.symm))

private theorem norm_height {p : ℕ} (hp : p.Prime) (po : p % 2=1)
    (f : G →+* ZMod ((p^2)^2)) {z : G} (H : PM (f z) (f (star z)))
    (N : z.re≠0 ∧ z.im≠0) : (p:ℤ)^8 < normZ z := by
  have gd := coordinates_four hp po f H
  have height {a : ℤ} (d : (↑((p^2)^2):ℤ)∣a) (a0 : a≠0) : (p:ℤ)^8≤a^2 := by
    have e := Int.le_of_dvd (abs_pos.mpr a0)
      (show (↑((p^2)^2):ℤ)∣|a| by rwa [dvd_abs])
    simp only [Nat.cast_pow,←pow_mul] at e
    nlinarith only [pow_le_pow_left₀ (show (0:ℤ)≤(p:ℤ)^4 by positivity) e 2,sq_abs a]
  rcases gd with h|h
  · change (p:ℤ)^8 < z.re^2+z.im^2
    linarith only [height h N.1,sq_pos_of_ne_zero N.2]
  · change (p:ℤ)^8 < z.re^2+z.im^2
    linarith only [height h N.2,sq_pos_of_ne_zero N.1]

def cornerCode (b : Bool) : ProfileCode := (2000,2,if b then 212 else 201)

private def strip (D : PrimeWords) (b : Bool) : Fin 4 → G :=
  ![D.a^4*(star D.a)^8*(star D.c)^4, (star D.a)^12*D.c^4,
    (star D.a)^12*(if b then ((D.r:G)^2) else (star D.c)^4),
    D.a^12*(if b then (star D.c)^4 else (D.r:G)^2)]

private theorem strip_align (D : PrimeWords) (b : Bool) (j : Fin 4) :
    |((star D.b)^4*strip D b j).im| = |offset (words D (cornerCode b).indices j)| := by
  have r : (D.r:G)=D.c*star D.c := by
    rw [←Int.cast_natCast,←D.nc,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have W : (star D.b)^4*strip D b j =
      (if j.val=3 then star ((words D (cornerCode b).indices j)^2)
       else (words D (cornerCode b).indices j)^2) := by
    cases b <;> fin_cases j <;>
      norm_num [cornerCode,ProfileCode.indices,strip,profile,words,fullWord,block,generators,
        exponents,star_mul,star_pow,star_star,mul_pow,r,Matrix.cons_val_two,
        Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] <;> ring
  rw [W]
  split
  · rw [Zsqrtd.im_star,abs_neg] <;> rfl
  · rfl

private theorem corner_height (D : PrimeWords) (b : Bool)
    (L : HasLayout D (cornerCode b).indices) : (D.p:ℤ)^8 < (D.r:ℤ)^(if b then 2 else 4) := by
  let V := strip D b
  have nz : (star D.b)^4≠0 := by
    apply pow_ne_zero
    apply EFEComposite.nonzero_of_norm_gt
    rw [normZ_star,D.nb]
    exact_mod_cast D.hq.one_lt
  obtain ⟨σ,C⟩ := signed_cross nz L (strip_align D b)
  have aP := primitive_gaussian_power D.hp D.po D.na 2
  have aN : normZ (D.a^2)=(D.p:ℤ)^2 := by rw [normZ_pow,D.na]
  have aO : Odd (normZ (D.a^2)) := by rw [aN]; exact (odd_prime D.po).pow
  obtain ⟨P⟩ := EFERunge.component_at_divisor aP aO (s:=D.p^2)
    (by simpa only [aN,Nat.cast_pow] using (dvd_refl ((D.p:ℤ)^2)))
  let f := P.f
  have kill : f D.a^4=0 := by simpa only [f,map_pow,←pow_mul] using P.kill
  have unit : IsUnit (f (star D.a)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (f (star D.a)*f (star D.a)) by
      simpa only [f,star_pow,star_mul,map_pow,map_mul,pow_two] using P.other)
  have ka (n : ℕ) (h : 4≤n) : f D.a^n=0 := by
    rw [show n=4+(n-4) by omega,pow_add,kill,zero_mul]
  have cUnit : IsUnit (f D.c) ∧ IsUnit (f (star D.c)) :=
    EFERunge.units_at_coprime_norm f (s:=D.p^2) (by
      rw [D.nc,Int.natAbs_natCast]
      exact ((Nat.coprime_primes D.hp D.hr).mpr D.pr).pow_left 2)
  have cN : (D.r:G)=D.c*star D.c := by
    rw [←Int.cast_natCast,←D.nc,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have cq : IsUnit (f (D.r:G)) := by rw [cN,map_mul]; exact cUnit.1.mul cUnit.2
  have v0 : f (V 0)=0 := by simp [V,strip,kill]
  have w0 : f (star (V 0))=0 := by simp [V,strip,star_mul,star_pow,ka 8 (by decide)]
  have w1 : f (star (V 1))=0 := by simp [V,strip,star_mul,star_pow,ka 12 (by decide)]
  have w2 : f (star (V 2))=0 := by cases b <;> simp [V,strip,star_mul,star_pow,ka 12 (by decide)]
  have w3 : IsUnit (f (star (V 3))) := by
    cases b
    · simpa [V,strip,star_mul,star_pow,star_natCast] using (cq.pow 2).mul (unit.pow 12)
    · simpa [V,strip,star_mul,star_pow] using (cUnit.1.pow 4).mul (unit.pow 12)
  have E := corner_face f σ C v0 w0 w1 w2 w3
  have E' : PM (f D.c^4) (if b then f (D.r:G)^2 else f (star D.c)^4) := by
    apply pm_cancel (unit.pow 12)
    cases b <;> simpa [V,strip,mul_comm] using E
  let n : ℕ := if b then 2 else 4
  have PMh : PM (f (D.c^n)) (f (star (D.c^n))) := by
    cases b
    · simpa [n,star_pow] using E'
    · have h : PM (f D.c^4) ((f D.c*f (star D.c))^2) := by
        simpa [cN,map_mul] using E'
      have k : PM (f D.c^2) (f (star D.c)^2) := by
        apply pm_cancel (cUnit.1.pow 2)
        simpa only [←pow_add,mul_pow,mul_comm] using h
      simpa [n,star_pow] using k
  have cp : EFEComposite.Primitive D.c := by
    simpa using primitive_gaussian_power D.hr D.ro D.nc 1
  have co : Odd (normZ D.c) := by rw [D.nc]; exact odd_prime D.ro
  have cg : 1<normZ D.c := by rw [D.nc]; exact_mod_cast D.hr.one_lt
  have npos : 0<n := by cases b <;> decide
  have bound := norm_height D.hp D.po f PMh (EFEComposite.pow_off_axes cp co cg npos)
  simpa only [normZ_pow,D.nc,n] using bound

/-- The two corner profiles with free row 0002 give incompatible p/r
heights after stripping that free row in both equations. -/
theorem excluded_corner (D : PrimeWords) (b : Bool) (L : HasLayout D (cornerCode b).indices) :
    False := by
  have P := corner_height D b L
  obtain ⟨σ,H⟩ := Coupled.signed_layout L
  have pp := positive_prime D.hp
  have rr := positive_prime D.hr
  cases b
  · have R : 6*(D.r:ℤ)^2 < ((D.p:ℤ)^2)^2 := by
      have T := (show Coupled.PairSpec from ⟨true,3,0,2,2,0⟩).height D
        (I:=(cornerCode false).indices) (by decide) H (by decide)
      change 6*(D.r:ℤ)^2 < ((D.p:ℤ)^2*(D.q:ℤ)^0)^2 at T
      simpa using T
    have R2 := pow_lt_pow_left₀ R (by positivity) (by decide : (2:ℕ)≠0)
    norm_num at P
    nlinarith only [R2,P,sq_nonneg ((D.r:ℤ)^2)]
  · have R : 6*(D.r:ℤ)^2 < ((D.p:ℤ)^4)^2 := by
      have T := (show Coupled.PairSpec from ⟨true,2,0,3,4,0⟩).height D
        (I:=(cornerCode true).indices) (by decide) H (by decide)
      change 6*(D.r:ℤ)^2 < ((D.p:ℤ)^4*(D.q:ℤ)^0)^2 at T
      simpa using T
    norm_num at P
    nlinarith only [R,P,sq_nonneg (D.r:ℤ)]

theorem square_excluded_corner (D : PrimeWords) (b : Bool)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D (cornerCode b).indices) (g 0 0-g 1 1) (g 0 2-g 1 1)) : False :=
  excluded_of_lines (fun L _ => excluded_corner D b L) lines distinct fit

#print axioms signed_cross
#print axioms square_excluded_corner
end ThreePrimeResidual.CubedContent.SingleStar
