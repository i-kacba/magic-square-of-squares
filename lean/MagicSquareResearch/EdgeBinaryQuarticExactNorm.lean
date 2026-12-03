import MagicSquareResearch.EdgeBinaryQuarticSameLift
import MagicSquareResearch.EdgeBinaryQuarticCornerQuotients

/-! Exact merged blocks and exact norms of the balanced-edge quotient. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open MagicSquares.Witness.SmoothEdge MagicSquares.Witness.EdgeSieve
open MagicSquares.Witness.EdgeSieve.FinitePole

private theorem abs_four (x : ℤ) : (x.natAbs : ℤ)^4 = x^4 := by
  rw [Int.natCast_natAbs,←abs_pow,abs_of_nonneg (by positivity)]

private theorem sign_square (b : Bool) : (signInt b : ℚ)^2=1 := by
  cases b <;> norm_num [signInt]

private theorem model_corner_norms {f e : ℕ} (fp : 0 < f) (w : Fin 4 → G)
    (wn : ∀ j, normZ (w j) = (e:ℤ)^2) {t y R S U : ℚ} {sb sc : Bool}
    (bs : 2 ∣ S.num.natAbs) (cu : 2 ∣ U.num.natAbs)
    (height : f = (R.den*R.num.natAbs)*((S.num.natAbs/2)*(U.num.natAbs/2)))
    (q : CoupledQuartics R S U)
    (eb : signedB t y = ((signInt sb*minusCorners w : ℤ) : ℚ)/(f:ℚ)^2)
    (ec : signedC t y = ((signInt sc*plusCorners w : ℤ) : ℚ)/(f:ℚ)^2)
    (η : ℚ) (sign : η^2=1)
    (hb : signedB t y=η*(integralLift R S U).coord (integralLift R S U).M)
    (hc : signedC t y=η*(integralLift R S U).coord (integralLift R S U).L)
    (b : Bool) :
    let m := R.den*R.num.natAbs
    let n := (S.num.natAbs/2)*(U.num.natAbs/2)
    let W := orientedSquare true (w 0)+orientedSquare b (w 1)
    normZ W=900*(m:ℤ)^8 ∨ normZ W=1600*(n:ℤ)^8 := by
  intro m n W
  let s := integralLift R S U
  have H := integral_lift_height bs cu height
  change s.H=160*(f:ℤ)^2 at H
  have f0 : (f:ℚ)≠0 := by exact_mod_cast fp.ne'
  have Hq : (s.H:ℚ)=160*(f:ℚ)^2 := by exact_mod_cast H
  have dbl {P Z : ℤ} {sg : Bool}
      (eq : ((signInt sg*P : ℤ):ℚ)/(f:ℚ)^2 = η*s.coord Z) :
      160*(P:ℚ)=(signInt sg:ℚ)*η*(Z:ℚ) := by
    have Q := eq
    rw [Coordinates.coord,Hq] at Q
    push_cast at Q
    field_simp [f0] at Q
    have s2 := sign_square sg
    linear_combination (signInt sg:ℚ)*Q-160*(P:ℚ)*s2
  have B := dbl (eb.symm.trans hb)
  have C := dbl (ec.symm.trans hc)
  let δ : ℚ := (signInt sb:ℚ)*(signInt sc:ℚ)*(signInt b:ℚ)
  have delta : δ^2=1 := by dsimp [δ]; rw [mul_pow,mul_pow,sign_square,sign_square,sign_square]; norm_num
  have sum : 160*((minusCorners w:ℚ)+(signInt b:ℚ)*(plusCorners w:ℚ)) =
      ((signInt sb:ℚ)*η)*((s.M:ℚ)+δ*(s.L:ℚ)) := by
    dsimp [δ]
    linear_combination B+(signInt b:ℚ)*C -
      η*(s.L:ℚ)*(signInt sc:ℚ)*(signInt b:ℚ)*sign_square sb
  have sq := congrArg (fun x : ℚ => x^2) sum
  simp only [mul_pow,sign_square,sign,one_mul] at sq
  have O := corner_sum_norm w (wn 0) (wn 1)
    (oriented_square_im true (w 0)) (oriented_square_im b (w 1))
    (sx:=signInt true) (sy:=signInt b)
    (by decide) (by cases b <;> decide)
    (oriented_square_re true (w 0)) (oriented_square_re b (w 1))
  change 4*normZ W = _ at O
  simp only [signInt,if_true,one_mul] at O
  change 4*normZ W = (minusCorners w+signInt b*plusCorners w)^2 at O
  have Oq := congrArg (fun z : ℤ => (z:ℚ)) O
  push_cast at Oq
  have all : 320^2*(normZ W:ℚ)=((s.M:ℚ)+δ*(s.L:ℚ))^2 := by
    linear_combination sq+160^2*Oq
  obtain ⟨neg,pos⟩ := corner_numerator_sums (integral_lift_equations q)
  have dM : s.L-s.M=320*(30*(m:ℤ)^4) := by
    change s.L-s.M=9600*s.A^4*s.D^4 at neg
    rw [neg]
    dsimp [s,m,integralLift]
    push_cast
    rw [mul_pow,←abs_pow,abs_of_nonneg (by positivity)]
    ring
  have dN : s.L+s.M=320*(40*(n:ℤ)^4) := by
    change s.L+s.M=50*s.B^4*s.C^4 at pos
    rw [pos]
    obtain ⟨K,bk⟩ := bs
    obtain ⟨J,cj⟩ := cu
    dsimp [s,n,integralLift]
    have bb : (S.num.natAbs:ℤ)=2*(K:ℤ) := by exact_mod_cast bk
    have cc : (U.num.natAbs:ℤ)=2*(J:ℤ) := by exact_mod_cast cj
    rw [←abs_four S.num,←abs_four U.num,bb,cc,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0),
      Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]
    ring
  have qm := congrArg (fun z : ℤ => (z:ℚ)) dM
  have qn := congrArg (fun z : ℤ => (z:ℚ)) dN
  push_cast at qm qn
  have ds := sq_eq_sq_iff_eq_or_eq_neg.mp (delta.trans (by norm_num : (1:ℚ)^2=1).symm)
  rcases ds with dp|dn
  · right
    rw [dp,one_mul,add_comm,qn] at all
    exact_mod_cast (show (normZ W:ℚ)=1600*(n:ℚ)^8 by linear_combination all/102400)
  · left
    rw [dn,neg_mul,one_mul,←sub_eq_add_neg, ←neg_sub,qm] at all
    exact_mod_cast (show (normZ W:ℚ)=900*(m:ℚ)^8 by linear_combination all/102400)

private theorem exact_factor {F m n N c d : ℕ} (big : 1 < m)
    (mf : m∣F) (FN : F^8∣N) (outside : m.Coprime (d*n^8))
    (coef : F.Coprime c)
    (choices : N=c*m^8 ∨ N=d*n^8) : F=m ∧ N=c*m^8 := by
  have h := (mf.trans (dvd_pow_self F (by decide : 8≠0))).trans FN
  have nc : N≠d*n^8 := by
    intro eq
    rw [eq] at h
    exact (by omega : m≠1) (Nat.eq_one_of_dvd_coprimes outside (dvd_refl _) h)
  have e := choices.resolve_right nc
  rw [e] at FN
  have div := (coef.pow_left 8).dvd_mul_left.mp FN
  exact ⟨Nat.dvd_antisymm ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 8≠0)).mp div) mf,e⟩

private theorem coprime_constants {f d : ℕ}
    (mod8 : ∀ p : ℕ, p.Prime → p∣f → p%8=1) (df : d∣f) :
    d.Coprime 900 ∧ d.Coprime 1600 := by
  have p2 : d.Coprime 2 := ((Nat.prime_two.coprime_iff_not_dvd).mpr
    (fun h => (by decide : ¬2%8=1) (mod8 2 Nat.prime_two (h.trans df)))).symm
  have p3 : d.Coprime 3 := ((Nat.prime_three.coprime_iff_not_dvd).mpr
    (fun h => (by decide : ¬3%8=1) (mod8 3 Nat.prime_three (h.trans df)))).symm
  have p5 : d.Coprime 5 := ((Nat.prime_five.coprime_iff_not_dvd).mpr
    (fun h => (by decide : ¬5%8=1) (mod8 5 Nat.prime_five (h.trans df)))).symm
  constructor
  · change d.Coprime (2^2*3^2*5^2)
    exact ((p2.pow_right 2).mul_right (p3.pow_right 2)).mul_right (p5.pow_right 2)
  · change d.Coprime (2^6*5^2)
    exact (p2.pow_right 6).mul_right (p5.pow_right 2)

set_option maxHeartbeats 600000 in
/-- The selected class gives the exact quartic pair and the exact Gaussian
quotient norm, for the original corners and a single signed upper lift. -/
theorem exact_merged_corner_norm {f : ℕ} {a b : ℤ} (fp : 0 < f)
    (edge : a+b=24*(f : ℤ)^2) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (prim : Primitive (grid ((e : ℤ)^2) a b))
      (inj : (grid ((e : ℤ)^2) a b).Injective2)
      (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
      (w u : Fin 4 → G) (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ j, normZ (w j) = (e : ℤ)^2) →
      (∀ j, offset (w j) = directions a b j) →
      (∀ i, normZ (π i) = (i : ℕ)) → (∀ i j, idx i j ≤ 2*e.factorization i) →
      (∀ j, (u j).norm.natAbs = 1 ∧ w j = u j * columnWords π (fun i => e.factorization i) idx j) →
      let label := endpointClass he fe idx 3
      (Finset.univ.image label).card = 3 →
      ∃ (t y R S U η : ℚ) (sa sb sc : Bool) (s : Bool × Bool) (g x z Q : G),
        let F := signBlock label s
        let m := R.den*R.num.natAbs
        let n := (S.num.natAbs/2)*(U.num.natAbs/2)
        let I := integralLift R S U
        AffineCover upperCover (1309,85,385) (((a-b:ℤ):ℚ)/(f : ℚ)^2) t y ∧
        t=1309*R^4 ∧ t+51=85*S^4 ∧ t+4851=385*U^4 ∧
        signedA t y = ((signInt sa*edgeProduct w : ℤ) : ℚ)/(f : ℚ)^2 ∧
        signedB t y = ((signInt sb*minusCorners w : ℤ) : ℚ)/(f : ℚ)^2 ∧
        signedC t y = ((signInt sc*plusCorners w : ℤ) : ℚ)/(f : ℚ)^2 ∧
        η^2=1 ∧ I.H=160*(f:ℤ)^2 ∧ signedB t y=η*I.coord I.M ∧ signedC t y=η*I.coord I.L ∧
        f=m*n ∧ normZ g=(F:ℤ)^2 ∧
        orientedRoot true (w 0)=g*x ∧ orientedRoot s.1 (w 1)=g*z ∧
        x^2+z^2=((F:ℤ)^2:ℤ)*Q ∧
        orientedSquare true (w 0)+orientedSquare s.1 (w 1)=g^2*((F:ℤ)^2:ℤ)*Q ∧
        ((F=m ∧ normZ Q=900 ∧ normZ x=(5*(n:ℤ))^2 ∧ normZ z=(5*(n:ℤ))^2 ∧
          (g^2*Q).im=24*(n:ℤ)^2) ∨
         (F=n ∧ normZ Q=1600 ∧ normZ x=(5*(m:ℤ))^2 ∧ normZ z=(5*(m:ℤ))^2 ∧
          (g^2*Q).im=24*(m:ℤ)^2)) := by
  classical
  intro e he fe prim inj sq w u π idx wn off norm bound words label count
  have f0 : (f : ℚ) ≠ 0 := by exact_mod_cast fp.ne'
  have fixed : |normalizedCorner e (a+b)|=24/25 := by
    rw [normalizedCorner,edge]
    have E : (e : ℚ) = 5*(f : ℚ) := by dsimp [e]; push_cast; ring
    rw [E]
    push_cast
    rw [show 24*(f:ℚ)^2/(5*f)^2=24/25 by field_simp [f0]; ring, abs_of_pos (by norm_num)]
  have pair : EdgePole.EdgePair a b (a+b) (a-b) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨mod8,no5⟩ := EdgePole.primitive_fifth_support fp prim sq pair fixed
  obtain ⟨t,y,R,S,U,sa,sb,sc,s,h,et,es,eu,ea,eb,ec,prod,_,merge⟩ :=
    three_classes_of_primitive_edge fp edge prim inj sq w u π idx wn off norm bound words count
  let m := R.den*R.num.natAbs
  let n := (S.num.natAbs/2)*(U.num.natAbs/2)
  let F := signBlock label s
  change f=m*n at prod
  change m∣F ∨ n∣F at merge
  have q : CoupledQuartics R S U := ⟨by linear_combination (es-et)/17,
    by linear_combination (eu-et)/77⟩
  have md : m∣f := by rw [prod]; exact dvd_mul_right _ _
  have nd : n∣f := by rw [prod]; exact dvd_mul_left _ _
  have odd : Odd R.den := by
    apply Nat.odd_iff.mpr
    by_contra no
    have d : 2∣R.den := Nat.dvd_of_mod_eq_zero (by omega)
    exact (by decide : ¬2%8=1) (mod8 2 Nat.prime_two
      ((d.trans (dvd_mul_right _ R.num.natAbs)).trans md))
  obtain ⟨bs,cu,cop⟩ := coupled_integer_blocks q odd
  have copmn : m.Coprime n := by
    have h02 := cop (i:=0) (j:=2) (by decide)
    have h03 := cop (i:=0) (j:=3) (by decide)
    have h12 := cop (i:=1) (j:=2) (by decide)
    have h13 := cop (i:=1) (j:=3) (by decide)
    exact (h02.mul_right h03).mul_left (h12.mul_right h13)
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff sq).mp inj
  have d1 := noncollision_on_quartics h et (EdgePole.noncollision fp ha hb pair fixed)
  obtain ⟨a1,b1,c1⟩ := quartic_coordinate_sizes h et q
  have m1 : 1 < m := by
    dsimp [m]
    have le : 1≤R.num.natAbs := by omega
    exact d1.trans_le (Nat.le_mul_of_pos_right _ le)
  have n1 : 1 < n := by
    dsimp [n]
    have l : 1<S.num.natAbs/2 := by have := Nat.odd_iff.mp odd; omega
    have r : 1≤U.num.natAbs/2 := by omega
    exact l.trans_le (Nat.le_mul_of_pos_right _ r)
  obtain ⟨η,η2,B,C⟩ := signed_corners_of_integral_lift h et es eu
  have HH := integral_lift_height bs cu prod
  obtain ⟨k,g,x,z,fk,kp,gn,hx,hz,nx,nz,cg,cx,_⟩ :=
    corner_quotients_of_physical_block fp no5 prim inj sq fixed w u π idx wn off norm bound words s
  change f=F*k at fk
  change normZ g=(F:ℤ)^2 at gn
  let W := orientedSquare true (w 0)+orientedSquare s.1 (w 1)
  have xS : orientedSquare true (w 0)=g^2*x^2 := by rw [←oriented_root_sq,hx,mul_pow]
  have zS : orientedSquare s.1 (w 1)=g^2*z^2 := by rw [←oriented_root_sq,hz,mul_pow]
  have hW : W=g^2*(x^2+z^2) := by rw [mul_add,←xS,←zS]
  have imW : W.im=24*(f:ℤ)^2 := by
    dsimp only [W]
    rw [Zsqrtd.im_add,oriented_square_im,oriented_square_im,off,off]
    exact edge
  have fdiv : (F:ℤ)^2∣24*(f:ℤ)^2 := by
    refine ⟨24*(k:ℤ)^2,?_⟩
    rw [show (f:ℤ)=(F:ℤ)*(k:ℤ) by exact_mod_cast fk]
    ring
  obtain ⟨Q,hQ⟩ := equal_norm_sum_content (x:=x^2) (y:=z^2) cg (cx.pow_right (n:=2))
    (by rw [normZ_pow,normZ_pow,nx,nz])
    (by rw [←hW,imW,gn]; exact fdiv)
  rw [gn] at hQ
  have gW : W=g^2*((F:ℤ)^2:ℤ)*Q := by rw [hW,hQ]; ring
  have gN : normZ W=(F:ℤ)^8*normZ Q := by
    have scalar (k : ℤ) : normZ (k:G)=k^2 := by
      simp only [normZ,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_pow (by decide : 2≠0),add_zero]
    rw [gW,normZ_mul,normZ_mul,normZ_pow,scalar,gn]
    ring
  have iQ : (g^2*Q).im=24*(k:ℤ)^2 := by
    rw [show W=(((F:ℤ)^2:ℤ):G)*(g^2*Q) by rw [gW]; ring,
      Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,add_zero] at imW
    have Fpos : 0<F := by
      by_contra! h
      rw [show F=0 by omega,zero_mul] at fk
      exact fp.ne' fk
    rw [show (f:ℤ)=(F:ℤ)*(k:ℤ) by exact_mod_cast fk] at imW
    apply mul_left_cancel₀ (show (F:ℤ)^2≠0 by positivity)
    linear_combination imW
  have choices : normZ W=900*(m:ℤ)^8 ∨ normZ W=1600*(n:ℤ)^8 :=
    model_corner_norms fp w wn bs cu prod q eb ec η η2 B C s.1
  let N := (normZ W).natAbs
  have cn : N=900*m^8 ∨ N=1600*n^8 := choices.imp
    (fun eq => by simpa [N,Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs eq)
    (fun eq => by simpa [N,Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs eq)
  have FN : F^8∣N := ⟨(normZ Q).natAbs,by
    simpa [N,Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs gN⟩
  have cf := coprime_constants mod8 (show F∣f from ⟨k,fk⟩)
  have cm := coprime_constants mod8 md
  have cn' := coprime_constants mod8 nd
  have finish {j l C : ℕ} (bf : 1 < j) (eq : F=j) (nj : N=C*j^8) (hw : f=j*l) :
      normZ Q=(C:ℤ) ∧ normZ x=(5*(l:ℤ))^2 ∧ normZ z=(5*(l:ℤ))^2 ∧
      (g^2*Q).im=24*(l:ℤ)^2 := by
    have j0 : (j:ℤ)^8≠0 := by positivity
    have N0 : 0 ≤ normZ W := by unfold normZ; positivity
    have WW : normZ W=(C:ℤ)*(j:ℤ)^8 := by
      have z := congrArg (fun m : ℕ => (m:ℤ)) nj
      simpa [N,Int.natCast_natAbs,abs_of_nonneg N0] using z
    rw [WW,eq] at gN
    have ee : j*l=j*k := hw.symm.trans (fk.trans (by rw [eq]))
    have kl : k=l := Nat.eq_of_mul_eq_mul_left (by omega : 0<j) ee.symm
    refine ⟨mul_left_cancel₀ j0 (by linear_combination -gN),
      by simpa [kl] using nx,by simpa [kl] using nz,by simpa [kl] using iQ⟩
  refine ⟨t,y,R,S,U,η,sa,sb,sc,s,g,x,z,Q,h,et,es,eu,ea,eb,ec,η2,HH,B,C,prod,gn,hx,hz,hQ,gW,?_⟩
  rcases merge with dm|dn
  · obtain ⟨eq,normeq⟩ := exact_factor m1 dm FN (cm.2.mul_right (copmn.pow_right 8)) cf.1 cn
    exact Or.inl ⟨eq,finish m1 eq normeq prod⟩
  · obtain ⟨eq,normeq⟩ := exact_factor n1 dn FN (cn'.1.mul_right (copmn.symm.pow_right 8)) cf.2 cn.symm
    exact Or.inr ⟨eq,finish n1 eq normeq (prod.trans (Nat.mul_comm m n))⟩

#print axioms exact_merged_corner_norm

end MagicSquareCenter.EdgeBinaryQuartic
