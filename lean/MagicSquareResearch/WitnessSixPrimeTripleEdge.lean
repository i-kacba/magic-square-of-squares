import MagicSquareResearch.WitnessSixPrimeTripleCorner

/-! Six simple split primes with three middle indices on the same physical edge. -/
namespace MagicSquareCenter.Witness.SixPrimeTripleEdge

open ThreePrimeResidual ThreePrimeResidual.Physical

abbrev Row := FivePrimeThreeStars.Row

def raw (P Q R S T U : G) : Fin 4 → G :=
  ![P^2*Q^2*R^2*(S*star S)*T^2*U^2,
    P^2*Q^2*(star R)^2*S^2*(T*star T)*(star U)^2,
    ((P*star P)*(Q*star Q)*(R*star R))*S^2*T^2*U^2,
    P^2*(star Q)^2*R^2*(star S)^2*T^2*(U*star U)]

def Aligned (P Q R S T U : Row) (a b : ℤ) : Prop :=
  ∀ j, offset (raw P.z Q.z R.z S.z T.z U.z j) = directions a b j

private theorem layout {P Q R S T U : Row} {a b : ℤ}
    (h : Aligned P Q R S T U a b) {M : Type*} [CommRing M] (f : G →+* M) :
    let w := fun j => diff f (raw P.z Q.z R.z S.z T.z U.z j)
    w 2 = w 0 + w 1 ∧ w 3 = w 0 - w 1 := by
  have ha : offset (raw P.z Q.z R.z S.z T.z U.z 0)=a := h 0
  have hb : offset (raw P.z Q.z R.z S.z T.z U.z 1)=b := h 1
  have hc : offset (raw P.z Q.z R.z S.z T.z U.z 2)=a+b := h 2
  have hd : offset (raw P.z Q.z R.z S.z T.z U.z 3)=a-b := h 3
  constructor
  · simp only [diff_eq,ha,hb,hc,Int.cast_add,mul_add]
  · simp only [diff_eq,ha,hb,hd,Int.cast_sub,mul_sub]

private theorem twice_at_edge {P Q R S T U : Row} {a b : ℤ}
    (h : Aligned P Q R S T U a b) {M : Type*} [CommRing M] (f : G →+* M)
    (z : diff f (raw P.z Q.z R.z S.z T.z U.z 2)=0) :
    diff f (raw P.z Q.z R.z S.z T.z U.z 3)=2*diff f (raw P.z Q.z R.z S.z T.z U.z 0) := by
  obtain ⟨C,D⟩ := layout h f
  dsimp only at C D
  linear_combination C+D-z

private theorem units_for (a b : Row) (ne : a.n≠b.n) (f : G →+* ZMod (a.n^2)) :
    IsUnit (f b.z) ∧ IsUnit (f (star b.z)) := norm_units a.prime b.prime ne b.norm f

def mixed (Q S U : G) : G := Q^2*S*U
def residual (H : G) : G := H^2-2*(star H)^2
def residualNorm (Q S U : G) : ℕ := (normZ (residual (mixed Q S U))).natAbs

private def commonFactor {M : Type*} [CommRing M] (f : G →+* M) (P R S T U : G) : M :=
  f (star P)^4*f (star R)^4*f S^2*f (star T)^4*f (star U)^2

private theorem vanishes {M : Type*} [CommRing M] (f : G →+* M)
    {P Q R S T U : Row} {a b : ℤ} (h : Aligned P Q R S T U a b)
    (k : f P.z^2=0 ∨ f R.z^2=0)
    (unit : IsUnit (commonFactor f P.z R.z S.z T.z U.z)) :
    f (residual (mixed Q.z S.z U.z))=0 := by
  let H := mixed Q.z S.z U.z
  let K := commonFactor f P.z R.z S.z T.z U.z
  have E₀ : diff f (raw P.z Q.z R.z S.z T.z U.z 0)= -((f (star H))^2*K) := by
    rcases k with k|k <;>
      simp [raw,diff,H,K,mixed,commonFactor,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,k] <;> ring
  have E₃ : diff f (raw P.z Q.z R.z S.z T.z U.z 3)= -((f H)^2*K) := by
    rcases k with k|k <;>
      simp [raw,diff,H,K,mixed,commonFactor,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,k] <;> ring
  have z : diff f (raw P.z Q.z R.z S.z T.z U.z 2)=0 := by
    rcases k with k|k <;>
      simp [raw,diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,k]
  have C := twice_at_edge h f z
  rw [E₀,E₃] at C
  have E : (f H)^2=2*(f (star H))^2 := by
    apply unit.mul_left_inj.mp
    linear_combination -C
  change f (residual H)=0
  simp [residual,map_sub,map_mul,map_pow,map_ofNat,E]

private theorem norm_divides (A : Row) (f : G →+* ZMod (A.n^2)) (w : G)
    (h : f w=0) : A.n^2 ∣ (normZ w).natAbs := by
  have E : (normZ w:G)=w*star w := by
    change (⟨normZ w,0⟩:G)=w*star w
    ext <;> simp [normZ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  have D := congrArg f E
  rw [map_mul,map_intCast,h,zero_mul] at D
  exact Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp D))

private theorem mixed_unit (A Q S U : Row) (q : A.n≠Q.n) (s : A.n≠S.n) (u : A.n≠U.n)
    (f : G →+* ZMod (A.n^2)) : IsUnit (f (star (mixed Q.z S.z U.z))) := by
  simp only [mixed,star_mul,star_pow,map_mul,map_pow]
  exact ((units_for A U u f).2).mul (((units_for A S s f).2).mul ((units_for A Q q f).2.pow 2))

private theorem mod_eight_of_residual (A : Row) (f : G →+* ZMod (A.n^2)) (H : G)
    (h : f (residual H)=0) (u : IsUnit (f (star H))) : A.n%8=1 := by
  let _ : Fact A.n.Prime := ⟨A.prime⟩
  let red : ZMod (A.n^2) →+* ZMod A.n := ZMod.castHom (dvd_pow_self _ (by decide : 2≠0)) _
  let g := red.comp f
  have E : g H^2=2*g (star H)^2 := by
    apply sub_eq_zero.mp
    simpa only [g,RingHom.comp_apply,residual,map_sub,map_mul,map_pow,map_ofNat,map_zero] using
      congrArg red h
  have nz : g (star H)≠0 := (u.map red).ne_zero
  have S : IsSquare (2 : ZMod A.n) := by
    refine ⟨g H / g (star H),?_⟩
    rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero 2 nz),E]
  let I : G := ⟨0,1⟩
  have J : g I^2 = -1 := by rw [←map_pow,show I^2= -1 by decide,map_neg,map_one]
  have minus : IsSquare (-1 : ZMod A.n) := ⟨g I,by simpa [pow_two] using J.symm⟩
  have M := ZMod.exists_sq_eq_neg_one_iff.mp minus
  have p2 : A.n≠2 := by have := A.odd; omega
  have := (ZMod.exists_sq_eq_two_iff p2).mp S
  omega

theorem inverse_at_p {P Q R S T U : Row} {a b : ℤ}
    (pq : P.n≠Q.n) (pr : P.n≠R.n) (ps : P.n≠S.n) (pt : P.n≠T.n) (pu : P.n≠U.n)
    (h : Aligned P Q R S T U a b) : (P.n^2 ∣ residualNorm Q.z S.z U.z) ∧ P.n%8=1 := by
  obtain ⟨⟨f,k,uP⟩⟩ := component P.prime P.odd P.norm
  have K : IsUnit (commonFactor f P.z R.z S.z T.z U.z) :=
    ((((uP.pow 4).mul ((units_for P R pr f).2.pow 4)).mul ((units_for P S ps f).1.pow 2)).mul
      ((units_for P T pt f).2.pow 4)).mul ((units_for P U pu f).2.pow 2)
  have E := vanishes f h (Or.inl k) K
  exact ⟨norm_divides P f _ E,mod_eight_of_residual P f _ E (mixed_unit P Q S U pq ps pu f)⟩

theorem inverse_at_r {P Q R S T U : Row} {a b : ℤ}
    (rp : R.n≠P.n) (rq : R.n≠Q.n) (rs : R.n≠S.n) (rt : R.n≠T.n) (ru : R.n≠U.n)
    (h : Aligned P Q R S T U a b) : (R.n^2 ∣ residualNorm Q.z S.z U.z) ∧ R.n%8=1 := by
  obtain ⟨⟨f,k,uR⟩⟩ := component R.prime R.odd R.norm
  have K : IsUnit (commonFactor f P.z R.z S.z T.z U.z) :=
    (((((units_for R P rp f).2.pow 4).mul (uR.pow 4)).mul ((units_for R S rs f).1.pow 2)).mul
      ((units_for R T rt f).2.pow 4)).mul ((units_for R U ru f).2.pow 2)
  have E := vanishes f h (Or.inr k) K
  exact ⟨norm_divides R f _ E,mod_eight_of_residual R f _ E (mixed_unit R Q S U rq rs ru f)⟩

theorem combined_inverse {P Q R S T U : Row} {a b : ℤ}
    (sep : ∀ i j : Fin 6, i≠j → (![P,Q,R,S,T,U] i).n ≠ (![P,Q,R,S,T,U] j).n)
    (h : Aligned P Q R S T U a b) : (P.n*R.n)^2 ∣ residualNorm Q.z S.z U.z := by
  have pr : P.n≠R.n := sep 0 2 (by decide)
  have pd : P.n^2 ∣ residualNorm Q.z S.z U.z :=
    (inverse_at_p (sep 0 1 (by decide)) pr (sep 0 3 (by decide))
      (sep 0 4 (by decide)) (sep 0 5 (by decide)) h).1
  have rd : R.n^2 ∣ residualNorm Q.z S.z U.z :=
    (inverse_at_r pr.symm (sep 2 1 (by decide)) (sep 2 3 (by decide))
      (sep 2 4 (by decide)) (sep 2 5 (by decide)) h).1
  rw [mul_pow]
  exact ((((Nat.coprime_primes P.prime R.prime).mpr pr).pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd pd rd

def normalQ (s : Bool) : G := ⟨4,if s then -1 else 1⟩
def normalS (s : Bool) : G := ⟨2,if s then -1 else 1⟩
def normalU (s : Bool) : G := ⟨5,if s then -4 else 4⟩

set_option maxHeartbeats 800000 in
private theorem small_table (a b c : Bool) :
    let n := residualNorm (normalQ a) (normalS b) (normalU c)
    0 < n ∧ n < 425^4 ∧ (∀ i : Fin 425, 1 < i.val → ¬ (i.val^2 ∣ n)) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- All eight normalized orientations with fixed Q, S and U norms.
No bound is assumed on P, R or T. -/
theorem localized_fibre {P Q R S T U : Row} {a b : ℤ} (i j k : Bool)
    (q : Q.z=normalQ i) (s : S.z=normalS j) (u : U.z=normalU k)
    (sep : ∀ v w : Fin 6, v≠w → (![P,Q,R,S,T,U] v).n ≠ (![P,Q,R,S,T,U] w).n)
    (h : Aligned P Q R S T U a b) : False := by
  let n := residualNorm (normalQ i) (normalS j) (normalU k)
  obtain ⟨pos,upper,small⟩ := small_table i j k
  have dv := combined_inverse sep h
  rw [q,s,u,mul_pow] at dv
  have pd : P.n^2 ∣ n := dvd_trans (dvd_mul_right _ _) dv
  have rd : R.n^2 ∣ n := dvd_trans (dvd_mul_left _ _) dv
  by_cases hp : P.n<425
  · exact small ⟨P.n,hp⟩ P.prime.one_lt pd
  by_cases hr : R.n<425
  · exact small ⟨R.n,hr⟩ R.prime.one_lt rd
  have hP : 425≤P.n := by omega
  have hR : 425≤R.n := by omega
  have L := Nat.pow_le_pow_left (Nat.mul_le_mul hP hR) 2
  simp only [mul_pow] at L
  have upper' : n < 425^2*425^2 := by simpa using upper
  exact (not_le_of_gt upper') (L.trans (Nat.le_of_dvd pos dv))

def linearCoefficient (P Q R S U : G) : G :=
  let v := raw P Q R S 1 U
  (v 2)^2+(v 3)^2-2*(v 0)^2

theorem linear_needed {P Q R S T U : Row} {a b : ℤ}
    (h : Aligned P Q R S T U a b) :
    (linearCoefficient P.z Q.z R.z S.z U.z*T.z^4).im=0 := by
  let v := raw P.z Q.z R.z S.z 1 U.z
  let w := raw P.z Q.z R.z S.z T.z U.z
  have a0 : (w 0)^2=(v 0)^2*T.z^4 := by
    simp [w,v,raw,star_one,one_mul,mul_one,mul_pow,←pow_mul] <;> ring
  have c2 : (w 2)^2=(v 2)^2*T.z^4 := by
    simp [w,v,raw,star_one,one_mul,mul_one,mul_pow,←pow_mul] <;> ring
  have d3 : (w 3)^2=(v 3)^2*T.z^4 := by
    simp [w,v,raw,star_one,one_mul,mul_one,mul_pow,←pow_mul] <;> ring
  have ha : ((w 0)^2).im=a := h 0
  have hc : ((w 2)^2).im=a+b := h 2
  have hd : ((w 3)^2).im=a-b := h 3
  rw [a0] at ha
  rw [c2] at hc
  rw [d3] at hd
  change (((v 2)^2+(v 3)^2-2*(v 0)^2)*T.z^4).im=0
  rw [sub_mul,add_mul,Zsqrtd.im_sub,Zsqrtd.im_add,hc,hd]
  rw [mul_assoc]
  have e : (2*((v 0)^2*T.z^4)).im=2*a := by
    change ((⟨2,0⟩:G)*((v 0)^2*T.z^4)).im=2*a
    simp [Zsqrtd.im_mul,ha]
  rw [e]
  ring

theorem zero_coefficient {A C D : G} (h : C+D-2*A=0)
    (hc : normZ C=normZ A) (hd : normZ D=normZ A) : C=A := by
  apply SixPrimeTripleCorner.zero_coefficient (D:= -star D)
  · simp only [star_neg,star_star,sub_neg_eq_add]
    linear_combination h
  · exact hc
  · simpa [normZ,Zsqrtd.re_star,Zsqrtd.im_star] using hd

def rowTypes : Fin 6 → Fin 4 → ℤ :=
  ![![1,1,0,1],![1,1,0,-1],![1,-1,0,1],![0,1,1,-1],![1,0,1,1],![1,-1,1,0]]

theorem distinct_row_types : ∀ i j : Fin 6, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

theorem full_rank_minor :
    (!![1,1,0,1;1,1,0,-1;1,-1,0,1;0,1,1,-1]:Matrix (Fin 4) (Fin 4) ℤ).det=4 := by
  decide +kernel

def crtWords : Fin 4 → G :=
  raw ⟨4,1⟩ ⟨5,4⟩ ⟨8,3⟩ ⟨172289,67170⟩ ⟨83327,-27968⟩ ⟨2588876161,-4⟩

def crtErrors : ℤ × ℤ :=
  let v := fun j => offset (crtWords j)
  (v 2-v 0-v 1,v 3-v 0+v 1)

theorem crt_control :
    (17*41*73:ℤ)^2 ∣ crtErrors.1 ∧ (17*41*73:ℤ)^2 ∣ crtErrors.2 ∧
    crtErrors.1≠0 ∧ crtErrors.2≠0 ∧ normZ (⟨2588876161,-4⟩:G)%8=1 := by
  decide +kernel

def controlWords : Fin 4 → G :=
  raw ⟨-9,46⟩ ⟨5,-12⟩ ⟨3,2⟩ ⟨3,2⟩ ⟨-119,-120⟩ ⟨5,12⟩

def controlB := offset (controlWords 1)
def controlGrid : Fin 3 → Fin 3 → ℤ := grid (13^26) 0 controlB
def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![13,17,7],![7,13,17],![17,7,13]]

theorem control_aligned : ∀ j, offset (controlWords j)=directions 0 controlB j := by
  decide +kernel

theorem control_grid :
    (∀ i j, 0 < controlRoots i j ∧ (13^12*controlRoots i j)^2=controlGrid i j) ∧
    Lines controlGrid (3*13^26) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

#print axioms inverse_at_p
#print axioms inverse_at_r
#print axioms combined_inverse
#print axioms localized_fibre
#print axioms linear_needed
#print axioms zero_coefficient
#print axioms distinct_row_types
#print axioms full_rank_minor
#print axioms crt_control
#print axioms control_aligned
#print axioms control_grid

end MagicSquareCenter.Witness.SixPrimeTripleEdge
