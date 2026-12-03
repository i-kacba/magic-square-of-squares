import MagicSquareResearch.TripleLightQuinticQuotientTranslate

/-! Transport of the quotient tests to the actual primitive Gaussian words. -/
namespace MagicSquareCenter.TripleLightQuinticQuotient
open ThreePrimeResidual
open TripleLightAllHalfEdge (SignedFit cornerScale quintic cubic remaining_charts cubic_components_excluded)
open ThreePrimeResidual.SharedEdge.Balanced (Sign)

structure PhysicalChart (t z : ℚ) : Prop where
  equation : quad t z=0
  regularTwo : t≠-2
  regularDouble : t≠-4/3
  regularCubic : t≠4*z-3
  regularMoment : moment t z≠0
  zInterior : 0<z ∧ z<1
  xInterior : 0<t^2*z ∧ t^2*z<1
  squareZ : IsSquare z
  squareComplement : IsSquare (1-z)
  squareXComplement : IsSquare (1-t^2*z)
  quarticLift : ∃ w : ℚ, w^2=quartic t ∧ z=(trace t+(3*t+4)*w)/(2*leading t)

private theorem from_integral_coordinates {L X Y U V : ℤ}
    (Lo : Odd L) (X0 : X≠0) (Y0 : Y≠0) (U0 : U≠0) (V0 : V≠0)
    (XC : X^2+U^2=L^2) (YC : Y^2+V^2=L^2)
    (Q : quintic L X Y=0) (C : cubic L X Y≠0) :
    PhysicalChart ((X:ℚ)/Y) (((Y:ℚ)/L)^2) := by
  let t : ℚ := (X:ℚ)/Y
  let z : ℚ := ((Y:ℚ)/L)^2
  let x : ℚ := (X:ℚ)/L
  let y : ℚ := (Y:ℚ)/L
  have Li : L≠0 := by intro h; obtain ⟨k,K⟩ := Lo; omega
  have Lq : (L:ℚ)≠0 := by exact_mod_cast Li
  have Yq : (Y:ℚ)≠0 := by exact_mod_cast Y0
  have Xq : (X:ℚ)≠0 := by exact_mod_cast X0
  have Uq : (U:ℚ)≠0 := by exact_mod_cast U0
  have Vq : (V:ℚ)≠0 := by exact_mod_cast V0
  have xy : x/y=t := by unfold x y t; field_simp
  have xz : t^2*z=x^2 := by unfold t z x; field_simp [Yq,Lq]
  have hc : x^2+((U:ℚ)/L)^2=1 := by
    have H : (X:ℚ)^2+(U:ℚ)^2=(L:ℚ)^2 := by exact_mod_cast XC
    unfold x
    field_simp [Lq]
    exact H
  have vc : z+((V:ℚ)/L)^2=1 := by
    have H : (Y:ℚ)^2+(V:ℚ)^2=(L:ℚ)^2 := by exact_mod_cast YC
    unfold z
    field_simp [Lq]
    exact H
  have H := congrArg (fun n : ℤ => (n:ℚ)) Q
  have Hq : quintic (1:ℚ) x y=0 := by
    unfold quintic at H ⊢
    push_cast at H
    unfold x y
    field_simp [Lq]
    linear_combination H
  have aq := (quotient_iff (div_ne_zero Yq Lq : y≠0)).mp Hq
  rw [xy] at aq
  have sqz : IsSquare z := ⟨y,by unfold z y; ring⟩
  have sqv : IsSquare (1-z) := ⟨(V:ℚ)/L,by nlinarith only [vc]⟩
  have sqx : IsSquare (1-t^2*z) := ⟨(U:ℚ)/L,by rw [xz]; nlinarith only [hc]⟩
  have t2 : t≠-2 := by intro h; rw [h] at aq; exact minus_two_excluded aq sqv
  have t43 : t≠-4/3 := by intro h; rw [h] at aq; exact double_root_excluded aq sqv
  have tC : t≠4*z-3 := by
    intro E
    apply C
    unfold cubic
    have H : (L:ℚ)^2*X-4*(Y:ℚ)^3+3*(L:ℚ)^2*Y=0 := by
      unfold t z at E
      field_simp [Yq,Lq] at E
      linear_combination E
    exact_mod_cast H
  have MM : (2*X*(X+Y)-L^2:ℤ)≠0 := by
    intro h
    obtain ⟨k,K⟩ := (show Odd (L^2) from Lo.pow)
    have E : 2*(X*(X+Y))-L^2=0 := by linear_combination h
    omega
  have momentM : moment t z*(L:ℚ)^2=(↑(2*X*(X+Y)-L^2:ℤ):ℚ) := by
    unfold moment t z
    push_cast
    field_simp [Yq,Lq]
  have nM : moment t z≠0 := by
    intro h
    rw [h,zero_mul] at momentM
    exact MM (by exact_mod_cast momentM.symm)
  refine ⟨aq,t2,t43,tC,nM,?_,?_,sqz,sqv,sqx,(quartic_iff t2 t43).mp aq⟩
  · exact ⟨sq_pos_of_ne_zero (div_ne_zero Yq Lq),by nlinarith only [vc,sq_pos_of_ne_zero (div_ne_zero Vq Lq)]⟩
  · rw [xz]
    exact ⟨sq_pos_of_ne_zero (div_ne_zero Xq Lq),by nlinarith only [hc,sq_pos_of_ne_zero (div_ne_zero Uq Lq)]⟩

/-- Both remaining signed cases give the regular quotient with all
three squares furnished by the complementary eighth-power coordinates. -/
theorem physical_charts {P Q R : G}
    (po : Odd (normZ P)) (qo : Odd (normZ Q)) (ro : Odd (normZ R))
    (PP : EFEComposite.Primitive P) (QP : EFEComposite.Primitive Q) (RP : EFEComposite.Primitive R)
    (Pgt : 1<normZ P) (Qgt : 1<normZ Q) (Rgt : 1<normZ R)
    (cop : (normZ P).natAbs.Coprime (normZ Q).natAbs)
    {s t v : ℤ} (S : Sign s) (T : Sign t) (V : Sign v) (board : SignedFit P Q R s t 1 v) :
    let A := (P*Q)^8
    let B := (star P*Q)^8
    let L := cornerScale P Q
    (s= -1 ∧ t= -1 ∧ PhysicalChart ((A.re:ℚ)/(-B.re:ℤ)) (((( -B.re:ℤ):ℚ)/L)^2)) ∨
    (t= -s ∧ PhysicalChart ((A.im:ℚ)/(-s*B.im:ℤ)) ((((-s*B.im:ℤ):ℚ)/L)^2)) := by
  let A := (P*Q)^8
  let B := (star P*Q)^8
  let L := cornerScale P Q
  have oA : Odd (normZ (P*Q)) := by rw [normZ_mul]; exact po.mul qo
  have oB : Odd (normZ (star P*Q)) := by rw [normZ_mul,normZ_star]; exact po.mul qo
  have gtA : 1<normZ (P*Q) := by rw [normZ_mul]; nlinarith
  have gtB : 1<normZ (star P*Q) := by rwa [normZ_mul,normZ_star,←normZ_mul]
  have Ps : EFEComposite.Primitive (star P) := by
    simpa only [EFEComposite.Primitive,Zsqrtd.re_star,Zsqrtd.im_star,Int.natAbs_neg] using PP
  have AA : A.re≠0 ∧ A.im≠0 :=
    EFEComposite.pow_off_axes (EFEComposite.primitive_mul PP QP cop) oA gtA (by decide : 0<8)
  have BB : B.re≠0 ∧ B.im≠0 :=
    EFEComposite.pow_off_axes (EFEComposite.primitive_mul Ps QP (by simpa only [normZ_star] using cop))
      oB gtB (by decide : 0<8)
  have AN : A.re^2+A.im^2=L^2 := by
    change normZ A=L^2
    simp [A,L,cornerScale,normZ_pow,normZ_mul,←pow_mul]
  have BN : B.re^2+B.im^2=L^2 := by
    change normZ B=L^2
    simp [B,L,cornerScale,normZ_pow,normZ_mul,normZ_star,←pow_mul]
  have Lo : Odd L := (po.mul qo).pow
  have CZ := cubic_components_excluded po qo PP QP Pgt cop S
  rcases remaining_charts po qo ro PP QP RP Pgt Rgt cop S T V board with ⟨sn,tn,Q⟩ | ⟨ts,Q⟩
  · have C : cubic L A.re (-B.re)≠0 := by simpa only [sn,neg_one_mul] using CZ.1
    exact Or.inl ⟨sn,tn,from_integral_coordinates Lo AA.1 (neg_ne_zero.mpr BB.1) AA.2 BB.2
      AN (by simpa only [neg_sq] using BN) Q C⟩
  · have Es : (-s)^2=1 := by rcases S with h|h <;> norm_num [h]
    have Ns : -s≠0 := by rcases S with h|h <;> norm_num [h]
    have CC : A.im^2+A.re^2=L^2 := by linarith only [AN]
    have NC : (-s*B.im)^2+B.re^2=L^2 := by rw [mul_pow,Es,one_mul]; linarith only [BN]
    exact Or.inr ⟨ts,from_integral_coordinates Lo AA.2 (mul_ne_zero Ns BB.2) AA.1 BB.1 CC NC Q CZ.2⟩

theorem PhysicalChart.weierstrass_squares {t z : ℚ} (P : PhysicalChart t z) :
    let X := -2*signedNorm t z
    let Y := 8*z+2*(signedNorm t z)^2+2*signedNorm t z-5
    Weierstrass X Y ∧ z=liftNumerator X Y/16 ∧
      IsSquare (liftNumerator X Y) ∧ IsSquare (16-liftNumerator X Y) := by
  obtain ⟨_,W,Z,C⟩ := to_weierstrass (ne_of_gt P.zInterior.1) P.regularCubic P.regularMoment P.equation
  refine ⟨W,by rw [Z]; ring,?_,?_⟩
  · obtain ⟨r,R⟩ := P.squareZ
    rw [Z,R]
    exact ⟨4*r,by ring⟩
  · obtain ⟨r,R⟩ := P.squareComplement
    rw [C,R]
    exact ⟨4*r,by ring⟩

/-- Both translated square tests hold at the same elliptic point of
either physical chart. The exceptional abscissae are absent. -/
theorem PhysicalChart.translated_tests {t z : ℚ} (P : PhysicalChart t z) :
    let X := -2*signedNorm t z
    let Y := 8*z+2*(signedNorm t z)^2+2*signedNorm t z-5
    Weierstrass X Y ∧ X≠-2 ∧ X≠2 ∧
    IsSquare (translatedX X Y (-2) (-1)/2) ∧ IsSquare (translatedX X Y 2 3+2) := by
  obtain ⟨W,Z,S,T⟩ := P.weierstrass_squares
  have J := vertical_fibres_excluded W (by linarith only [Z,P.zInterior.1])
    (by linarith only [Z,P.zInterior.2]) S
  exact ⟨W,J.1,J.2,(square_tests_by_translation W J.1 J.2).mp ⟨S,T⟩⟩

#print axioms PhysicalChart.translated_tests

#print axioms physical_charts
#print axioms PhysicalChart.weierstrass_squares
end MagicSquareCenter.TripleLightQuinticQuotient

