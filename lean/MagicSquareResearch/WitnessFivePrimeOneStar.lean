import MagicSquareResearch.WitnessFivePrimeGrouped
import MagicSquareResearch.ThreePrimeLayoutContent

/-! Five distinct row types with a single balanced corner. -/
namespace MagicSquareCenter.Witness.FivePrimeOneStar

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant errors determinant_needed)

def raw (P Q R S T : G) : Fin 4 → G :=
  ![P*star P*Q^2*R^2*S^2*T^2, P^2*Q^2*R^2*(star S)^2*T^2,
    P^2*Q^2*(star R)^2*S^2*T^2, P^2*(star Q)^2*R^2*S^2*T^2]

def projectionSign : Fin 4 → Bool := ![true,true,true,false]

def projected (P Q R S T : G) (j : Fin 4) :=
  (signedG (projectionSign j) ((raw P Q R S T j)^2)).im

def strip (P Q R Z : G) : Fin 4 → G :=
  ![(P*star P)^2*Q^4*R^4*Z,
    P^4*Q^4*R^4*star Z,
    P^4*Q^4*(star R)^4*Z,
    -(P^4*(star Q)^4*R^4*Z)]

theorem projected_word (P Q R S T : G) (j : Fin 4) :
    projected P Q R S T j=(T^4*strip P Q R (S^4) j).im := by
  apply congrArg Zsqrtd.im
  fin_cases j <;> simp [raw,strip,projectionSign,signedG,mul_pow,←pow_mul,star_pow] <;> ring

private theorem strip_linear (P Q R Z : G) :
    strip P Q R Z=fun j => (Z.re:G)*strip P Q R 1 j+(Z.im:G)*strip P Q R ⟨0,1⟩ j := by
  funext j
  fin_cases j <;> ext <;>
    simp [strip,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add] <;> ring

def A (P Q R : G) : ℤ := area (errors (strip P Q R 1)).1 (errors (strip P Q R 1)).2

def B (P Q R : G) : ℤ :=
  area (errors (strip P Q R 1)).1 (errors (strip P Q R ⟨0,1⟩)).2 +
    area (errors (strip P Q R ⟨0,1⟩)).1 (errors (strip P Q R 1)).2

def C (P Q R : G) : ℤ := area (errors (strip P Q R ⟨0,1⟩)).1 (errors (strip P Q R ⟨0,1⟩)).2

theorem determinant_form (P Q R Z : G) :
    determinant (strip P Q R Z)=A P Q R*Z.re^2+B P Q R*Z.re*Z.im+C P Q R*Z.im^2 := by
  rw [strip_linear]
  exact OneStarRankFour.determinant_quadratic _ _ Z.re Z.im

/-- The tangent phase with Q=R=S and T=conj Q³ gives a repeated physical
board for any P, with the balanced corner offset zero. -/
theorem tangent_anchor (P Q : G) (j : Fin 4) :
    projected P Q Q Q ((star Q)^3) j=directions 0 (P^4*Q^8*(star Q)^16).im j := by
  have H : ((P*star P)^2*Q^12*(star Q)^12).im=0 := by
    have e : star ((P*star P)^2*Q^12*(star Q)^12)=(P*star P)^2*Q^12*(star Q)^12 := by
      simp only [star_mul,star_pow,star_star]
      ring
    have I := congrArg Zsqrtd.im e
    rw [Zsqrtd.im_star] at I
    omega
  rw [projected_word]
  fin_cases j
  · have E : (((star Q)^3)^4*strip P Q Q (Q^4) 0)=(P*star P)^2*Q^12*(star Q)^12 := by
      simp [strip,←pow_mul] <;> ring
    change ((((star Q)^3)^4)*strip P Q Q (Q^4) 0).im=_
    rw [E,H]
    rfl
  · have E : (((star Q)^3)^4*strip P Q Q (Q^4) 1)=P^4*Q^8*(star Q)^16 := by
      simp [strip,←pow_mul,star_pow] <;> ring
    change ((((star Q)^3)^4)*strip P Q Q (Q^4) 1).im=_
    rw [E]
    rfl
  · have E : (((star Q)^3)^4*strip P Q Q (Q^4) 2)=P^4*Q^8*(star Q)^16 := by
      simp [strip,←pow_mul] <;> ring
    change ((((star Q)^3)^4)*strip P Q Q (Q^4) 2).im=_
    rw [E]
    simp [directions]
  · have E : (((star Q)^3)^4*strip P Q Q (Q^4) 3)=-(P^4*Q^8*(star Q)^16) := by
      simp [strip,←pow_mul] <;> ring
    change ((((star Q)^3)^4)*strip P Q Q (Q^4) 3).im=_
    rw [E,Zsqrtd.im_neg]
    simp [directions]

private theorem imag_divides {p : ℕ} (hp : p.Prime) (op : p%2=1)
    (f : G →+* ZMod (p^2)) (w : G) (h : f w=f (star w)) :
    (↑(p^2):ℤ) ∣ w.im := by
  have two : IsUnit (2 : ZMod (p^2)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d:=2) (by decide) (a:=2)).2
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    have := hp.two_le
    omega
  let I : G := ⟨0,1⟩
  have II : I * (-I) = 1 := by decide
  have fi : IsUnit (f I) := IsUnit.of_mul_eq_one (f (-I))
    (by simpa only [map_mul,map_one] using congrArg f II)
  have e : w-star w=(2:G)*I*(w.im:ℤ) := by
    ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  have eq := congrArg f e
  simp only [map_sub,map_mul,map_ofNat,map_intCast,h,sub_self] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((two.mul fi).mul_right_inj.mp (by simpa using eq.symm))

/-- The two layout equations at the balanced corner force congruence of
the R and Q fourth-power phases, independently of both free directions. -/
theorem starred_phase_divides {p s t : ℕ} {P Q R S T : G} {a b : ℤ}
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime) (op : p%2=1) (ps : p≠s) (pt : p≠t)
    (NP : normZ P=p) (NS : normZ S=s) (NT : normZ T=t)
    (aligned : ∀ j, projected P Q R S T j=directions a b j) :
    (↑(p^2):ℤ) ∣ ((R*star Q)^4).im := by
  obtain ⟨⟨f,kill,uP⟩⟩ := component hp op NP
  have kill4 : f P^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw P Q R S T 0)=0 := by
    change diff f (P*star P*Q^2*R^2*S^2*T^2)=0
    simp [diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have h₀ : offset (raw P Q R S T 0)=a := by
    simpa [projected,projectionSign,signedG,offset,directions] using aligned 0
  have h₂ : offset (raw P Q R S T 2)=a+b := by
    simpa [projected,projectionSign,signedG,offset,directions] using aligned 2
  have h₃ : -offset (raw P Q R S T 3)=a-b := by
    simpa [projected,projectionSign,signedG,offset,directions,Zsqrtd.im_neg] using aligned 3
  have relation : offset (raw P Q R S T 2)-offset (raw P Q R S T 3)=
      2*offset (raw P Q R S T 0) := by omega
  have d : diff f (raw P Q R S T 2)-diff f (raw P Q R S T 3)=
      2*diff f (raw P Q R S T 0) := by
    simp only [diff_eq]
    have H := congrArg (fun x : ℤ => (x:ZMod (p^2))) relation
    push_cast at H
    linear_combination f (⟨0,2⟩:G)*H
  rw [Z,mul_zero] at d
  let K := f (star P)^4*f (star S)^4*f (star T)^4
  have unitK : IsUnit K :=
    ((uP.pow 4).mul ((norm_units hp hs ps NS f).2.pow 4)).mul
      ((norm_units hp ht pt NT f).2.pow 4)
  have C2 : diff f (raw P Q R S T 2)= -(f ((R*star Q)^4)*K) := by
    change diff f (P^2*Q^2*(star R)^2*S^2*T^2)=_
    simp [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have D3 : diff f (raw P Q R S T 3)= -(f (star ((R*star Q)^4))*K) := by
    change diff f (P^2*(star Q)^2*R^2*S^2*T^2)=_
    simp [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have eq := sub_eq_zero.mp d
  rw [C2,D3] at eq
  exact imag_divides hp op f _ (unitK.mul_left_inj.mp (neg_inj.mp eq))

/-- The normalized rational slice has the same circle-intersection
quartic for every relative phase η, once both circles are rotated by η. -/
theorem rotated_circle_equation {l er ei nr ni mr mi ur ui : ℚ}
    (U : ur^2+ui^2=1)
    (re : (mr-er-l*(nr-er))*ur-(mi-ei-l*(ni-ei))*ui=1+l)
    (im : (mr-er-l*(nr-er))*ui+(mi-ei-l*(ni-ei))*ur=0) :
    (mr-er-l*(nr-er))^2+(mi-ei-l*(ni-ei))^2=(1+l)^2 := by
  have H := congrArg (·^2) re
  have I := congrArg (·^2) im
  linear_combination H+I-((mr-er-l*(nr-er))^2+(mi-ei-l*(ni-ei))^2)*U


def rowTypes : Fin 5 → Fin 4 → ℤ :=
  ![![0,1,1,1],![1,1,1,-1],![1,1,-1,1],![1,-1,1,1],![1,1,1,1]]

theorem distinct_row_types : ∀ i j : Fin 5, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

/-- Subtracting the first column from the last three leaves this minor
in the four extreme rows of the physical sign matrix. -/
theorem reduced_minor : (!![0,0,-2;0,-2,0;-2,0,0] : Matrix (Fin 3) (Fin 3) ℤ).det=8 := by
  norm_num [Matrix.det_fin_three] <;> decide +kernel

def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![24134045,27389999,20363993],
    ![20363993,24134045,27389999],
    ![27389999,20363993,24134045]]

def controlGrid : Fin 3 → Fin 3 → ℤ :=
  let P : G := ⟨2,1⟩
  let Q : G := ⟨3,2⟩
  grid ((5*13^6)^2) 0 (P^4*Q^8*(star Q)^16).im

theorem control_grid :
    (∀ i j, 0<controlRoots i j ∧ (controlRoots i j)^2=controlGrid i j) ∧
    Lines controlGrid (3*(5*13^6)^2) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

def residueCertificate (P Q R : G) (m : ℕ) : Prop :=
  (A P Q R ≠ 0) ∧ (0 < m) ∧ (∀ t : Fin m,
    (t.val : ZMod m)^2 ≠ ((B P Q R^2 - 4*A P Q R*C P Q R : ℤ) : ZMod m))

instance (P Q R : G) (m : ℕ) : Decidable (residueCertificate P Q R m) := by
  unfold residueCertificate
  infer_instance

/-- A nonsquare discriminant excludes all directions over Q, even if a
chosen nonzero direction in Gaussian integers vanishes modulo m. -/
theorem excluded_of_certificate {P Q R S T : G} {a b : ℤ} {m : ℕ}
    (cert : residueCertificate P Q R m) (hs : S≠0) (ht : T≠0)
    (aligned : ∀ j, projected P Q R S T j=directions a b j) : False := by
  obtain ⟨leading,pos,table⟩ := cert
  let Z := S^4
  have nz : Z.re≠0 ∨ Z.im≠0 := by
    by_contra! h
    apply pow_ne_zero 4 hs
    ext
    · exact h.1
    · exact h.2
  have align := determinant_needed (W:=T^4) (pow_ne_zero 4 ht)
    (fun j => (projected_word P Q R S T j).symm.trans (aligned j))
  change determinant (strip P Q R Z)=0 at align
  rw [determinant_form P Q R Z] at align
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp
    (FivePrimeGrouped.square_of_direction leading nz align)
  let _ : NeZero m := ⟨Nat.ne_of_gt pos⟩
  let q : ZMod m := u
  have disc : ((B P Q R^2-4*A P Q R*C P Q R:ℤ):ZMod m)=q^2 := by
    simpa only [q,Int.cast_pow] using congrArg (fun z : ℤ => (z:ZMod m)) hu
  apply table ⟨q.val,q.val_lt⟩
  simpa only [ZMod.natCast_zmod_val] using disc.symm

def liveP : G := ⟨2,1⟩
def liveQ : G := ⟨5,2⟩
def liveR : G := ⟨140,-19⟩

theorem live_certificate : residueCertificate liveP liveQ liveR 19 := by
  decide +kernel

/-- The selected noncolliding real section has a complete obstruction
to rational lifting, with the two free generators unrestricted. -/
theorem excluded_live_pair {S T : G} {a b : ℤ} (hs : S≠0) (ht : T≠0)
    (h : ∀ j, projected liveP liveQ liveR S T j=directions a b j) : False :=
  excluded_of_certificate live_certificate hs ht h

#print axioms distinct_row_types
#print axioms reduced_minor
#print axioms control_grid
#print axioms excluded_live_pair
#print axioms projected_word
#print axioms determinant_form
#print axioms tangent_anchor
#print axioms starred_phase_divides
#print axioms rotated_circle_equation

end MagicSquareCenter.Witness.FivePrimeOneStar
