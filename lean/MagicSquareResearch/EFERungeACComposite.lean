import MagicSquareResearch.EFERungeACCompositeFace
import MagicSquareResearch.EFERungeACFibersBounds
import MagicSquareResearch.EFERungeACSmallSymmetry

/-! A/C determinants for primitive Gaussian blocks of coprime odd norms. -/
namespace ThreePrimeResidual.EFERungeACComposite

open EFEPhaseFibers EFEPhaseTorus EFERunge EFERungeBD EFERungeAC EFERunge.ACFibers

private theorem curve_zero (d s t v : Bool) {a c : G}
    (A : EFEComposite.Primitive a) (C : EFEComposite.Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1<normZ a) (cg : 1<normZ c)
    (cop : (normZ a).natAbs.Coprime (normZ c).natAbs)
    (det : EFECoordinate.determinant (if d then .C else .A) a c s t v=0) :
    eval (phase a) (phase c) (curve d s t v)=0 := by
  have E := equation_of_det _ (EFEComposite.nonzero_of_norm_gt ag) (EFEComposite.nonzero_of_norm_gt cg) s t v det
  rw [factorization d s t v] at E
  obtain ⟨H₁,H₂⟩ := EFEComposite.phase_product_off_axes A C ao co ag cg cop
  apply (mul_eq_zero.mp E).resolve_left
  cases boundary d s t v with
  | none => exact one_ne_zero
  | plus => exact fun e => H₂ (eq_neg_of_add_eq_zero_left e)
  | minus => exact sub_ne_zero.mpr H₁

private theorem odd_norm_data {a : G} (ao : Odd (normZ a)) (ag : 1<normZ a) :
    (normZ a).natAbs%2=1 ∧ normZ a=((normZ a).natAbs:ℤ) := by
  have na : ((normZ a).natAbs:ℤ)=normZ a := by
    rw [Int.natCast_natAbs,abs_of_pos (by omega)]
  have odd : Odd ((normZ a).natAbs:ℤ) := by rwa [na]
  exact ⟨by exact_mod_cast Int.odd_iff.mp odd,na.symm⟩

private def central (d s t v : Bool) : ℤ := 2*coefficientSum (halfTerms d s t v)

private theorem dyadic_axis (d s t v : Bool) {a c z : G}
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1<normZ a) (cg : 1<normZ c)
    (value : eval (phase a) (phase c) (small d s t v)=emb z) :
    if antisymmetric d s t v then z.re=0 ∧ (16:G)∣z
    else z.im=0 ∧ (64:G)∣z-(central d s t v:G) := by
  let P := halfTerms d s t v
  have E := congrArg (eval (phase a) (phase c)) (pair_certificate d s t v)
  simp only [eval_normalize,eval_append,eval_neg,eval_nil,←sub_eq_add_neg,sub_eq_zero] at E
  have Q : eval (phase a) (phase c) (pairedTerms P (antisymmetric d s t v)) = emb z := E.symm.trans value
  have Ar := reciprocal_axes P a c
  obtain ⟨pa,na⟩ := odd_norm_data ao ag
  obtain ⟨pc,nc⟩ := odd_norm_data co cg
  have Hr := congruences_of_odd_norms P (EFEComposite.nonzero_of_norm_gt ag)
    (EFEComposite.nonzero_of_norm_gt cg) pa pc na nc
  cases e : antisymmetric d s t v with
  | false =>
    rw [e] at Q
    exact ⟨Ar.1 z Q,Hr.1 z Q⟩
  | true =>
    rw [e] at Q
    exact ⟨Ar.2 z Q,Hr.2 z Q⟩

set_option maxRecDepth 8192 in
private theorem parity (d s t v : Bool) :
    antisymmetric d s t v = expectedAntisymmetric d s v := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

private theorem masses (d s t v : Bool) :
    limit d s t v = if d then 8 else if s=v then 62 else 50 := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem real_constants (s t v : Bool) (a : antisymmetric false s t v=false) (e : s=v) :
    central false s t v=22 ∨ central false s t v= -62 := by
  revert a e
  cases s <;> cases t <;> cases v <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem imaginary_constants (s t v : Bool) (a : antisymmetric false s t v=false) (e : s≠v) :
    central false s t v= -2 ∨ central false s t v= -6 := by
  revert a e
  cases s <;> cases t <;> cases v <;> decide +kernel

private theorem arithmetic (d s t v : Bool) {p : ℕ} (hp : p.Prime) (p5 : 5≤p)
    {k : ℤ} (bound : |k|≤(limit d s t v:ℤ))
    (cong : if antisymmetric d s t v then (16:ℤ)∣k else (64:ℤ)∣k-central d s t v)
    (divides : (p:ℤ)^2 ∣ k^2-squareTarget d s v) : False := by
  rw [masses] at bound
  cases d with
  | true =>
    apply C_impossible p5 (by simpa using bound)
    cases v
    · exact Or.inl (by simpa [squareTarget] using divides)
    · exact Or.inr (by simpa [squareTarget,sub_neg_eq_add] using divides)
  | false =>
    by_cases sv : s=v
    · apply real_A_impossible hp p5 (by simpa [sv] using bound) _
        (by simpa [squareTarget,sv,sub_neg_eq_add] using divides)
      unfold realAResidue
      cases a : antisymmetric false s t v with
      | true =>
        simp [a] at cong
        exact Or.inr (Or.inr (Or.inr (Or.inr (Int.emod_eq_zero_of_dvd cong))))
      | false =>
        simp [a] at cong
        rcases real_constants s t v a sv with h|h <;> rw [h] at cong <;> omega
    · have B : |k|≤50 := by simpa [sv] using bound
      obtain ⟨lo,hi⟩ := abs_le.mp B
      apply imaginary_A_impossible hp p5 B _ (by simpa [squareTarget,sv] using divides)
      unfold imaginaryAResidue
      cases a : antisymmetric false s t v with
      | true =>
        simp [a] at cong
        exact Or.inl (Int.emod_eq_zero_of_dvd cong)
      | false =>
        simp [a] at cong
        rcases imaginary_constants s t v a sv with h|h <;> rw [h] at cong <;> omega

private theorem square_divisor {p : ℕ} {f : G →+* ZMod (p^2)} {z : G} {k b : ℤ}
    (coords : z*z=(⟨k,0⟩:G)) (red : (f z)^2=(b:ZMod (p^2))) :
    (p:ℤ)^2 ∣ k-b := by
  have E := congrArg f coords
  rw [map_mul,←pow_two (f z),red,←Zsqrtd.intCast_val,map_intCast] at E
  have e : ((k-b:ℤ):ZMod (p^2))=0 := by rw [Int.cast_sub,←E,sub_self]
  simpa only [Int.natCast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e

/-- All sixteen physical A/C determinants stay nonzero for arbitrary
primitive Gaussian blocks of coprime odd norms greater than one. -/
theorem determinant_ne_zero (d s t v : Bool) {a c : G}
    (A : EFEComposite.Primitive a) (C : EFEComposite.Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1<normZ a) (cg : 1<normZ c)
    (cop : (normZ a).natAbs.Coprime (normZ c).natAbs) :
    EFECoordinate.determinant (if d then .C else .A) a c s t v≠0 := by
  intro det
  have F := curve_zero d s t v A C ao co ag cg cop det
  have chart_value (j : Chart) :
      eval (phase a) (phase c) (charts d s t v j) = eval (phase a) (phase c) (small d s t v) := by
    simp [charts,eval_normalize,eval_multiply _ _ (EFEComposite.phase_ne_zero ag) (EFEComposite.phase_ne_zero cg),F]
  obtain ⟨z,value,bound⟩ := bounded_of_composite_presentations A C ao co ag cg cop
    _ _ (support d s t v) chart_value
  rw [mass_exact] at bound
  have axis := dyadic_axis d s t v ao co ag cg value
  obtain ⟨p,hp,p4,pd,⟨P⟩⟩ := exists_split_component A ao ag
  have p5 : 5≤p := by have := hp.two_le; omega
  have po : p%2=1 := by omega
  have S := square_at_component d s t v hp po ag cg P (cop.coprime_dvd_left pd) F value
  cases e : antisymmetric d s t v with
  | false =>
    simp [e] at axis
    have pe : expectedAntisymmetric d s v=false := (parity d s t v).symm.trans e
    have square : z*z=(⟨z.re^2,0⟩:G) := by
      ext <;> simp [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,axis.1]
    have div : (p:ℤ)^2 ∣ z.re^2-squareTarget d s v :=
      square_divisor (f:=P.f) square (by simpa [gaussianSquareTarget,pe] using S)
    have B := (Complex.abs_re_le_norm (z:ℂ)).trans bound
    rw [←GaussianInt.intCast_re] at B
    have gdiv : ((64:ℤ):G)∣z-(central d s t v:G) := by
      simpa [central,Int.cast_mul] using axis.2
    have D := (Zsqrtd.intCast_dvd _ _).mp gdiv
    exact arithmetic d s t v hp p5 (by exact_mod_cast B)
      (by simpa [e] using D.1) div
  | true =>
    simp [e] at axis
    have pe : expectedAntisymmetric d s v=true := (parity d s t v).symm.trans e
    have square : z*z=(⟨-(z.im^2),0⟩:G) := by
      ext <;> simp [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,axis.1]
    have div : (p:ℤ)^2 ∣ -(z.im^2)-(-squareTarget d s v) :=
      square_divisor (f:=P.f) square (by simpa [gaussianSquareTarget,pe] using S)
    have div' : (p:ℤ)^2 ∣ z.im^2-squareTarget d s v := by
      rw [show -(z.im^2)-(-squareTarget d s v) = -(z.im^2-squareTarget d s v) by ring] at div
      exact dvd_neg.mp div
    have B := (Complex.abs_im_le_norm (z:ℂ)).trans bound
    rw [←GaussianInt.intCast_im] at B
    have gdiv : ((16:ℤ):G)∣z := axis.2
    have D := (Zsqrtd.intCast_dvd _ _).mp gdiv
    exact arithmetic d s t v hp p5 (by exact_mod_cast B)
      (by simpa [e] using D.2) div'

#print axioms determinant_ne_zero
end ThreePrimeResidual.EFERungeACComposite
