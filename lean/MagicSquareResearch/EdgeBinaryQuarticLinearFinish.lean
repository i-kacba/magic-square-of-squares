import MagicSquareResearch.EdgeBinaryQuarticSameLift
import MagicSquareResearch.EdgeBinaryQuarticResidualNorms

/-! The diagonal quartics exclude an exact split of the merged block. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open ThreePrimeResidual MagicSquares.Witness.SmoothEdge MagicSquares.Witness.EdgeSieve

def linearSplit (x y : G) (p q : ℕ) : Prop :=
  ∃ U V : G, x+gaussianI*y=((p:ℤ)^2:ℤ)*U ∧ x-gaussianI*y=((q:ℤ)^2:ℤ)*V

private theorem abs_pow_even (x : ℤ) (n : ℕ) (even : Even n) :
    (x.natAbs:ℤ)^n=x^n := by
  rw [Int.natCast_natAbs,←abs_pow,abs_of_nonneg (even.pow_nonneg _)]

private theorem scalar_norm (k : ℤ) : normZ (k:G)=k^2 := by
  simp only [normZ,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_pow (by decide : 2≠0),add_zero]

private theorem linear_product (x y : G) :
    (x+gaussianI*y)*(x-gaussianI*y)=x^2+y^2 := by
  have i2 : gaussianI^2=(-1:G) := by
    ext <;> norm_num [gaussianI,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul]
  calc
    _ = x^2-gaussianI^2*y^2 := by ring
    _ = _ := by rw [i2]; ring

private theorem residual_product {x y U V Q : G} {p q N : ℕ}
    (pp : 0 < p) (qp : 0 < q)
    (eq : x^2+y^2=(((p*q:ℕ):ℤ)^2:ℤ)*Q) (nQ : normZ Q=(N:ℤ))
    (plus : x+gaussianI*y=((p:ℤ)^2:ℤ)*U)
    (minus : x-gaussianI*y=((q:ℤ)^2:ℤ)*V) :
    (normZ U).natAbs*(normZ V).natAbs=N := by
  have H := congrArg normZ (show (x+gaussianI*y)*(x-gaussianI*y)=(((p*q:ℕ):ℤ)^2:ℤ)*Q by
    rw [linear_product,eq])
  rw [plus,minus,normZ_mul,normZ_mul,normZ_mul,normZ_mul,scalar_norm,scalar_norm,scalar_norm,nQ] at H
  push_cast at H
  have E : normZ U*normZ V=(N:ℤ) := by
    apply mul_left_cancel₀ (show ((p:ℤ)*(q:ℤ))^4≠0 by positivity)
    linear_combination H
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs E

private theorem square_eq_of_fourth {A D : ℤ} (e : A^4=D^4) : A^2=D^2 := by
  have H : (A^2-D^2)*(A^2+D^2)=0 := by linear_combination e
  rcases mul_eq_zero.mp H with H|H
  · exact sub_eq_zero.mp H
  · nlinarith [sq_nonneg A,sq_nonneg D]

/-- The residual norm pair 10,90 gives the repeated-cell quartic
abscissa in either order. -/
theorem first_split_quartic_collision {A D B C : ℤ} (d : D≠0)
    (hB : 77*A^4+3*D^4=80*B^4) (hC : 17*A^4+63*D^4=80*C^4)
    (rel : 10*D^4+90*A^4=100*(B*C)^2 ∨ 90*D^4+10*A^4=100*(B*C)^2) :
    A^2=D^2 := by
  have E := congrArg₂ (·*·) hB hC
  rcases rel with h|h
  · have hs : D^4+9*A^4=10*(B*C)^2 := by linarith
    have H := congrArg (fun z : ℤ => z^2) hs
    have W : 125*((A^4-D^4)*(31*A^4+D^4))=0 := by linear_combination 64*H-E
    have P := (mul_eq_zero.mp W).resolve_left (by decide)
    have np : 31*A^4+D^4≠0 := by
      have dp : 0<D^4 := by
        rw [show D^4=(D^2)^2 by ring]
        exact sq_pos_of_ne_zero (pow_ne_zero _ d)
      positivity
    exact square_eq_of_fourth (sub_eq_zero.mp ((mul_eq_zero.mp P).resolve_right np))
  · have hs : 9*D^4+A^4=10*(B*C)^2 := by linarith
    have H := congrArg (fun z : ℤ => z^2) hs
    have W : 15*((D^4-A^4)*(83*A^4+333*D^4))=0 := by linear_combination 64*H-E
    have P := (mul_eq_zero.mp W).resolve_left (by decide)
    have np : 83*A^4+333*D^4≠0 := by
      have dp : 0<D^4 := by
        rw [show D^4=(D^2)^2 by ring]
        exact sq_pos_of_ne_zero (pow_ne_zero _ d)
      positivity
    exact square_eq_of_fourth (sub_eq_zero.mp ((mul_eq_zero.mp P).resolve_right np)).symm

private theorem coprime_square_ratio {A D : ℤ} {p c : ℕ} (hp : p.Prime)
    (cp : ¬p∣c) (co : A.natAbs.Coprime D.natAbs)
    (eq : (p:ℤ)*A^2=(c:ℤ)*D^2) : False := by
  have E : p*A.natAbs^2=c*D.natAbs^2 := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs eq
  have d2 : p∣D.natAbs^2 := (hp.dvd_mul.mp (E ▸ dvd_mul_right p (A.natAbs^2))).resolve_left cp
  have d := hp.dvd_of_dvd_pow d2
  obtain ⟨j,hj⟩ := d
  have A2 : A.natAbs^2=c*p*j^2 := by
    rw [hj] at E
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination E
  have a2 : p∣A.natAbs^2 := ⟨c*j^2,by rw [A2]; ring⟩
  have gcd := Nat.dvd_gcd (hp.dvd_of_dvd_pow a2) (show p∣D.natAbs from ⟨j,hj⟩)
  exact hp.not_dvd_one (co.gcd_eq_one ▸ gcd)

/-- The residual norm pair 20,80 gives the same collision. The other
algebraic roots have nonsquare ratios of coprime integers. -/
theorem second_split_quartic_collision {A D B C : ℤ}
    (co : A.natAbs.Coprime D.natAbs)
    (hB : 77*A^4+3*D^4=80*B^4) (hC : 17*A^4+63*D^4=80*C^4)
    (rel : 20*B^4+80*C^4=100*(D*A)^2 ∨ 80*B^4+20*C^4=100*(D*A)^2) :
    A^2=D^2 := by
  rcases rel with e|e
  · have H : 5*((A^2-D^2)*(29*A^2-51*D^2))=0 := by linear_combination 4*e+hB+4*hC
    rcases mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by decide)) with h|h
    · exact sub_eq_zero.mp h
    · exact (coprime_square_ratio (p:=29) (c:=51) (by decide) (by decide) co (sub_eq_zero.mp h)).elim
  · have H : 25*((A^2-D^2)*(13*A^2-3*D^2))=0 := by linear_combination 4*e+4*hB+hC
    rcases mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by decide)) with h|h
    · exact sub_eq_zero.mp h
    · exact (coprime_square_ratio (p:=13) (c:=3) (by decide) (by decide) co (sub_eq_zero.mp h)).elim

private theorem fourths_on_halves {R S U : ℚ} (q : CoupledQuartics R S U)
    (bs : 2∣S.num.natAbs) (cu : 2∣U.num.natAbs) :
    let A : ℤ := R.num.natAbs
    let D : ℤ := R.den
    let B : ℤ := ↑(S.num.natAbs/2 : ℕ)
    let C : ℤ := ↑(U.num.natAbs/2 : ℕ)
    77*A^4+3*D^4=80*B^4 ∧ 17*A^4+63*D^4=80*C^4 := by
  intro A D B C
  have bb : (S.num.natAbs:ℤ)=2*B := by
    dsimp [B]
    exact_mod_cast (Nat.mul_div_cancel' bs).symm
  have cc : (U.num.natAbs:ℤ)=2*C := by
    dsimp [C]
    exact_mod_cast (Nat.mul_div_cancel' cu).symm
  have eA : A^4=R.num^4 := abs_pow_even _ _ (by decide)
  obtain ⟨s,u⟩ := coupled_integral_equations q
  change 77*R.num^4+3*D^4=5*S.num^4 at s
  change 17*R.num^4+63*D^4=5*U.num^4 at u
  rw [←abs_pow_even S.num 4 (by decide),bb] at s
  rw [←abs_pow_even U.num 4 (by decide),cc] at u
  rw [eA]
  exact ⟨by linear_combination s,by linear_combination u⟩

private theorem coprime_support {f d : ℕ}
    (primes : ∀ p : ℕ, p.Prime → p∣f → p%8=1) (df : d∣f) :
    Odd d ∧ ¬5∣d := by
  constructor
  · apply Nat.odd_iff.mpr
    by_contra h
    exact (by decide : ¬2%8=1) (primes 2 Nat.prime_two ((Nat.dvd_of_mod_eq_zero (by omega)).trans df))
  · intro h
    exact (by decide : ¬5%8=1) (primes 5 Nat.prime_five (h.trans df))

/-- The single-lift collision implication consumes the exact norms and
the assignment of the two rational square factors, in either order. -/
theorem assigned_merged_pair_collision {v t y R S U : ℚ} {f : ℕ} {x z Q : G}
    (fp : 0<f) (h : AffineCover upperCover (1309,85,385) v t y)
    (et : t=1309*R^4) (es : t+51=85*S^4) (eu : t+4851=385*U^4)
    (primes : ∀ p : ℕ, p.Prime → p∣f → p%8=1) :
    let D := R.den
    let A := R.num.natAbs
    let B := S.num.natAbs/2
    let C := U.num.natAbs/2
    let m := D*A
    let n := B*C
    f=m*n →
    ((normZ Q=900 ∧ x^2+z^2=((m:ℤ)^2:ℤ)*Q ∧
        normZ x=(5*(n:ℤ))^2 ∧ normZ z=(5*(n:ℤ))^2 ∧
        (linearSplit x z D A ∨ linearSplit x z A D)) ∨
     (normZ Q=1600 ∧ x^2+z^2=((n:ℤ)^2:ℤ)*Q ∧
        normZ x=(5*(m:ℤ))^2 ∧ normZ z=(5*(m:ℤ))^2 ∧
        (linearSplit x z B C ∨ linearSplit x z C B))) →
    v^2=576 := by
  intro D A B C m n prod split
  have q : CoupledQuartics R S U := ⟨by linear_combination (es-et)/17,
    by linear_combination (eu-et)/77⟩
  have md : m∣f := by rw [prod]; exact dvd_mul_right _ _
  have nd : n∣f := by rw [prod]; exact dvd_mul_left _ _
  have dD : D∣f := (dvd_mul_right D A).trans md
  have dA : A∣f := (dvd_mul_left A D).trans md
  have dB : B∣f := (dvd_mul_right B C).trans nd
  have dC : C∣f := (dvd_mul_left C B).trans nd
  have pD : 0<D := Nat.pos_of_dvd_of_pos dD fp
  have pA : 0<A := Nat.pos_of_dvd_of_pos dA fp
  have pB : 0<B := Nat.pos_of_dvd_of_pos dB fp
  have pC : 0<C := Nat.pos_of_dvd_of_pos dC fp
  obtain ⟨oD,nD⟩ := coprime_support primes dD
  obtain ⟨oA,nA⟩ := coprime_support primes dA
  obtain ⟨oB,nB⟩ := coprime_support primes dB
  obtain ⟨oC,nC⟩ := coprime_support primes dC
  have oM := (coprime_support primes md).1
  have oN := (coprime_support primes nd).1
  obtain ⟨bs,cu,_⟩ := coupled_integer_blocks q oD
  obtain ⟨eqB,eqC⟩ := fourths_on_halves q bs cu
  change 77*(A:ℤ)^4+3*(D:ℤ)^4=80*(B:ℤ)^4 at eqB
  change 17*(A:ℤ)^4+63*(D:ℤ)^4=80*(C:ℤ)^4 at eqC
  have co : ((A:ℤ).natAbs).Coprime ((D:ℤ).natAbs) := by simpa only [A,D,Int.natAbs_natCast] using R.reduced
  have run900 {p q : ℕ} (pp : 0<p) (qp : 0<q) (po : Odd p) (qo : Odd q)
      (p5 : ¬5∣p) (q5 : ¬5∣q) (hh : m=p*q)
      (N : normZ Q=900) (E : x^2+z^2=((m:ℤ)^2:ℤ)*Q)
      (nx : normZ x=(5*(n:ℤ))^2) (nz : normZ z=(5*(n:ℤ))^2)
      (l : linearSplit x z p q) :
      10*(p:ℤ)^4+90*(q:ℤ)^4=100*(n:ℤ)^2 ∨
        90*(p:ℤ)^4+10*(q:ℤ)^4=100*(n:ℤ)^2 := by
    obtain ⟨u,w,plus,minus⟩ := l
    have P := residual_product pp qp (hh ▸ E) N plus minus
    obtain ⟨sum,classes,_⟩ := linear_factor_residual_norms po qo oN p5 q5 nx nz plus minus
    rcases classes P with ⟨a,b⟩|⟨a,b⟩
    · left; rw [a,b] at sum; linear_combination sum
    · right; rw [a,b] at sum; linear_combination sum
  have run1600 {p q : ℕ} (pp : 0<p) (qp : 0<q) (po : Odd p) (qo : Odd q)
      (p5 : ¬5∣p) (q5 : ¬5∣q) (hh : n=p*q)
      (N : normZ Q=1600) (E : x^2+z^2=((n:ℤ)^2:ℤ)*Q)
      (nx : normZ x=(5*(m:ℤ))^2) (nz : normZ z=(5*(m:ℤ))^2)
      (l : linearSplit x z p q) :
      20*(p:ℤ)^4+80*(q:ℤ)^4=100*(m:ℤ)^2 ∨
        80*(p:ℤ)^4+20*(q:ℤ)^4=100*(m:ℤ)^2 := by
    obtain ⟨u,w,plus,minus⟩ := l
    have P := residual_product pp qp (hh ▸ E) N plus minus
    obtain ⟨sum,_,classes⟩ := linear_factor_residual_norms po qo oM p5 q5 nx nz plus minus
    rcases classes P with ⟨a,b⟩|⟨a,b⟩
    · left; rw [a,b] at sum; linear_combination sum
    · right; rw [a,b] at sum; linear_combination sum
  have ad : (A:ℤ)^2=(D:ℤ)^2 := by
    rcases split with ⟨N,E,nx,nz,l|l⟩|⟨N,E,nx,nz,l|l⟩
    · apply first_split_quartic_collision (by positivity) eqB eqC
      simpa only [n,Nat.cast_mul] using run900 pD pA oD oA nD nA rfl N E nx nz l
    · apply first_split_quartic_collision (by positivity) eqB eqC
      rcases run900 pA pD oA oD nA nD (Nat.mul_comm ..) N E nx nz l with z|z
      · exact Or.inr (by simpa only [n,Nat.cast_mul,add_comm] using z)
      · exact Or.inl (by simpa only [n,Nat.cast_mul,add_comm] using z)
    · apply second_split_quartic_collision co eqB eqC
      simpa only [m,Nat.cast_mul] using run1600 pB pC oB oC nB nC rfl N E nx nz l
    · apply second_split_quartic_collision co eqB eqC
      rcases run1600 pC pB oC oB nC nB (Nat.mul_comm ..) N E nx nz l with z|z
      · exact Or.inr (by simpa only [m,Nat.cast_mul,add_comm] using z)
      · exact Or.inl (by simpa only [m,Nat.cast_mul,add_comm] using z)
  have Aq : (R.num:ℚ)^2=(R.den:ℚ)^2 := by
    rw [show (A:ℤ)^2=R.num^2 from abs_pow_even _ _ (by decide)] at ad
    exact_mod_cast ad
  apply (upper_collision_abscissa h).mpr
  rw [et]
  have r2 : R^2=1 := by
    rw [←R.num_div_den,div_pow,Aq]
    exact div_self (by positivity)
  rw [show R^4=(R^2)^2 by ring,r2]
  norm_num

#print axioms first_split_quartic_collision
#print axioms second_split_quartic_collision
#print axioms assigned_merged_pair_collision

end MagicSquareCenter.EdgeBinaryQuartic
