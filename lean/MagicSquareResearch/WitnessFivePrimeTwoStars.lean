import MagicSquareResearch.WitnessFivePrimeOneStar

/-! Separate balanced corner and edge in a five-row squarefree layout. -/
namespace MagicSquareCenter.Witness.FivePrimeTwoStars

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant errors determinant_needed)

def raw (P Q R S T : G) : Fin 4 → G :=
  ![P*star P*Q^2*R^2*S^2*T^2, P^2*Q^2*R^2*(star S)^2*T^2,
    P^2*(Q*star Q)*R^2*S^2*T^2, P^2*Q^2*(star R)^2*S^2*T^2]

def projectionSign : Fin 4 → Bool := ![true,true,true,false]

def projected (P Q R S T : G) (j : Fin 4) :=
  (signedG (projectionSign j) ((raw P Q R S T j)^2)).im

def strip (P Q R Z : G) : Fin 4 → G :=
  ![(P*star P)^2*Q^4*R^4*Z,
    P^4*Q^4*R^4*star Z,
    P^4*(Q*star Q)^2*R^4*Z,
    -(P^4*Q^4*(star R)^4*Z)]

theorem projected_word (P Q R S T : G) (j : Fin 4) :
    projected P Q R S T j=(T^4*strip P Q R (S^4) j).im := by
  apply congrArg Zsqrtd.im
  fin_cases j <;> simp [raw,strip,projectionSign,signedG,mul_pow,←pow_mul,star_pow] <;> ring

private theorem diff_layout {P Q R S T : G} {a b : ℤ}
    (h : ∀ j, projected P Q R S T j=directions a b j)
    {M : Type*} [CommRing M] (f : G →+* M) :
    diff f (raw P Q R S T 2)=diff f (raw P Q R S T 0)+diff f (raw P Q R S T 1) ∧
    -diff f (raw P Q R S T 3)=diff f (raw P Q R S T 0)-diff f (raw P Q R S T 1) := by
  have ha : offset (raw P Q R S T 0)=a := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 0
  have hb : offset (raw P Q R S T 1)=b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 1
  have hc : offset (raw P Q R S T 2)=a+b := by
    simpa [projected,projectionSign,signedG,offset,directions] using h 2
  have hd : -offset (raw P Q R S T 3)=a-b := by
    simpa [projected,projectionSign,signedG,offset,directions,Zsqrtd.im_neg] using h 3
  constructor
  · simp only [diff_eq,ha,hb,hc,Int.cast_add,mul_add]
  · simp only [diff_eq,ha,hb,←mul_neg,←Int.cast_neg,hd,Int.cast_sub,mul_sub]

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

/-- The balanced corner forces equality of the fourth phase of R
and the squared phase of Q in the split component at p². -/
theorem corner_phase_divides {p q s t : ℕ} {P Q R S T : G} {a b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (ht : t.Prime) (op : p%2=1)
    (pq : p≠q) (ps : p≠s) (pt : p≠t) (NP : normZ P=p)
    (NQ : normZ Q=q) (NS : normZ S=s) (NT : normZ T=t)
    (aligned : ∀ j, projected P Q R S T j=directions a b j) :
    (↑(p^2):ℤ) ∣ (R^4*(star Q)^2).im := by
  obtain ⟨⟨f,kill,uP⟩⟩ := component hp op NP
  have kill4 : f P^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw P Q R S T 0)=0 := by
    change diff f (P*star P*Q^2*R^2*S^2*T^2)=0
    simp [diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := diff_layout aligned f
  have eq : diff f (raw P Q R S T 2)=diff f (raw P Q R S T 3) := by
    linear_combination L.1+L.2+2*Z
  let K := f (star P)^4*f (star S)^4*f (star T)^4*f (star Q)^2
  have unitK : IsUnit K :=
    (((uP.pow 4).mul ((norm_units hp hs ps NS f).2.pow 4)).mul
      ((norm_units hp ht pt NT f).2.pow 4)).mul ((norm_units hp hq pq NQ f).2.pow 2)
  have C2 : diff f (raw P Q R S T 2)= -(f (star (R^4*(star Q)^2))*K) := by
    change diff f (P^2*(Q*star Q)*R^2*S^2*T^2)=_
    simp [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  have D3 : diff f (raw P Q R S T 3)= -(f (R^4*(star Q)^2)*K) := by
    change diff f (P^2*Q^2*(star R)^2*S^2*T^2)=_
    simp [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,K] <;> ring
  rw [C2,D3] at eq
  exact imag_divides hp op f _ (unitK.mul_left_inj.mp (neg_inj.mp eq)).symm

/-- At the balanced edge the two remaining corner offsets are opposite
modulo q². The other edge simultaneously constrains R against P and S. -/
theorem edge_component_equations {p q r s t : ℕ} {P Q R S T : G} {a b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (oq : q%2=1)
    (qp : q≠p) (qr : q≠r) (qs : q≠s) (qt : q≠t)
    (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r) (NS : normZ S=s) (NT : normZ T=t)
    (aligned : ∀ j, projected P Q R S T j=directions a b j) :
    ∃ f : G →+* ZMod (q^2), IsUnit (f (star R)*f S) ∧
      f R^4*f (star P)^2= -2*f (star R)^4*f P^2 ∧
      (f R*f (star S))^4=2*(f (star R)*f S)^4 := by
  obtain ⟨⟨f,kill,uQ⟩⟩ := component hq oq NQ
  have kill4 : f Q^4=0 := by rw [show 4=2*2 by decide,pow_mul,kill,zero_pow (by decide)]
  have Z : diff f (raw P Q R S T 2)=0 := by
    change diff f (P^2*(Q*star Q)*R^2*S^2*T^2)=0
    simp [diff,star_mul,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill]
  have L := diff_layout aligned f
  have eqA : diff f (raw P Q R S T 3)= -2*diff f (raw P Q R S T 0) := by
    linear_combination Z-L.1-L.2
  have eqB : diff f (raw P Q R S T 3)= 2*diff f (raw P Q R S T 1) := by
    linear_combination L.1-L.2-Z
  let M := f (star Q)^4*f (star T)^4
  have uM : IsUnit M := (uQ.pow 4).mul ((norm_units hq ht qt NT f).2.pow 4)
  have uP := (norm_units hq hp qp NP f).2
  have uR := (norm_units hq hr qr NR f).2
  have uS := norm_units hq hs qs NS f
  have A0 : diff f (raw P Q R S T 0)=
      -(f P^2*f (star P)^2*f (star R)^4*f (star S)^4*M) := by
    change diff f (P*star P*Q^2*R^2*S^2*T^2)=_
    simp [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,M] <;> ring
  have B1 : diff f (raw P Q R S T 1)= -(f (star P)^4*f (star R)^4*f S^4*M) := by
    change diff f (P^2*Q^2*R^2*(star S)^2*T^2)=_
    simp [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,M] <;> ring
  have D3 : diff f (raw P Q R S T 3)= -(f (star P)^4*f R^4*f (star S)^4*M) := by
    change diff f (P^2*Q^2*(star R)^2*S^2*T^2)=_
    simp [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,kill4,M] <;> ring
  rw [D3,A0] at eqA
  rw [D3,B1] at eqB
  refine ⟨f,uR.mul uS.1,?_,?_⟩
  · apply (((uP.pow 2).mul (uS.2.pow 4)).mul uM).mul_left_inj.mp
    linear_combination -eqA
  · apply ((uP.pow 4).mul uM).mul_left_inj.mp
    linear_combination -eqB

theorem edge_two_is_fourth {p q r s t : ℕ} {P Q R S T : G} {a b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (oq : q%2=1)
    (qp : q≠p) (qr : q≠r) (qs : q≠s) (qt : q≠t)
    (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r) (NS : normZ S=s) (NT : normZ T=t)
    (aligned : ∀ j, projected P Q R S T j=directions a b j) :
    ∃ x : ZMod q, x^4=2 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let red : ZMod (q^2) →+* ZMod q := ZMod.castHom (dvd_pow_self q (by decide : 2≠0)) _
  obtain ⟨f,U,_,E⟩ := edge_component_equations hp hq hr hs ht oq qp qr qs qt NP NQ NR NS NT aligned
  let u := red (f R*f (star S))
  let v := red (f (star R)*f S)
  have eq : u^4=2*v^4 := by
    simpa only [u,v,map_pow,map_mul,map_ofNat] using congrArg red E
  have nv : v≠0 := (U.map red).ne_zero
  refine ⟨u/v,?_⟩
  rw [div_pow,eq]
  exact (div_eq_iff (pow_ne_zero 4 nv)).2 rfl

private theorem small_table : ∀ q : Fin 73, q.val%4=1 → q.val.Prime →
    ∀ x : Fin q.val, (x.val:ZMod q.val)^4≠2 := by
  decide +kernel

/-- The whole split-prime range below 73 has an obstruction at the
balanced edge, before choosing either free generator. -/
theorem no_fourth_two_small {q : ℕ} (hq : q.Prime) (hq₄ : q%4=1) (bound : q<73) :
    ¬∃ x : ZMod q, x^4=2 := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  rintro ⟨x,hx⟩
  exact small_table ⟨q,bound⟩ hq₄ hq ⟨x.val,x.val_lt⟩
    (by simpa only [ZMod.natCast_zmod_val] using hx)

/-- Exclusion in the original signed words, independent of generator size. -/
theorem excluded_small_edge {p q r s t : ℕ} {P Q R S T : G} {a b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hq₄ : q%4=1) (bound : q<73) (qp : q≠p) (qr : q≠r) (qs : q≠s) (qt : q≠t)
    (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r) (NS : normZ S=s) (NT : normZ T=t)
    (aligned : ∀ j, projected P Q R S T j=directions a b j) : False :=
  no_fourth_two_small hq hq₄ bound
    (edge_two_is_fourth hp hq hr hs ht (by omega) qp qr qs qt NP NQ NR NS NT aligned)

def rowTypes : Fin 5 → Fin 4 → ℤ :=
  ![![0,1,1,1],![1,1,0,1],![1,1,1,-1],![1,-1,1,1],![1,1,1,1]]

theorem distinct_row_types : ∀ i j : Fin 5, i≠j →
    (∃ k, rowTypes i k≠rowTypes j k) ∧ (∃ k, rowTypes i k≠ -rowTypes j k) := by
  decide +kernel

theorem reduced_minor : (!![0,-1,0;0,0,-2;-2,0,0] : Matrix (Fin 3) (Fin 3) ℤ).det= -4 := by
  norm_num [Matrix.det_fin_three] <;> decide +kernel

/-- The rational tangent has Q=B², R=S=B and T=conj B⁴.
The vanishing corner offset gives repeated entries. -/
theorem tangent_anchor (P B : G) (j : Fin 4) :
    projected P (B^2) B B ((star B)^4) j=directions 0 (P^4*B^12*(star B)^20).im j := by
  have H : ((P*star P)^2*B^16*(star B)^16).im=0 := by
    have e : star ((P*star P)^2*B^16*(star B)^16)=(P*star P)^2*B^16*(star B)^16 := by
      simp only [star_mul,star_pow,star_star]
      ring
    have I := congrArg Zsqrtd.im e
    rw [Zsqrtd.im_star] at I
    omega
  rw [projected_word]
  fin_cases j
  · have E : (((star B)^4)^4*strip P (B^2) B (B^4) 0)=(P*star P)^2*B^16*(star B)^16 := by
      simp [strip,←pow_mul] <;> ring
    change (((star B)^4)^4*strip P (B^2) B (B^4) 0).im=_
    rw [E,H]
    rfl
  · have E : (((star B)^4)^4*strip P (B^2) B (B^4) 1)=P^4*B^12*(star B)^20 := by
      simp [strip,←pow_mul,star_pow] <;> ring
    change (((star B)^4)^4*strip P (B^2) B (B^4) 1).im=_
    rw [E]
    rfl
  · have E : (((star B)^4)^4*strip P (B^2) B (B^4) 2)=P^4*B^12*(star B)^20 := by
      simp [strip,←pow_mul,mul_pow,star_pow] <;> ring
    change (((star B)^4)^4*strip P (B^2) B (B^4) 2).im=_
    rw [E]
    simp [directions]
  · have E : (((star B)^4)^4*strip P (B^2) B (B^4) 3)=-(P^4*B^12*(star B)^20) := by
      simp [strip,←pow_mul] <;> ring
    change (((star B)^4)^4*strip P (B^2) B (B^4) 3).im=_
    rw [E,Zsqrtd.im_neg]
    simp [directions]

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


/-- Multiplying out the split ratio gives the direct or reciprocal CRT chart. -/
theorem slope_relation {F : Type*} [CommRing F] (u x y i : F) :
    u*(x-i*y)=x+i*y ↔ (u-1)*x=i*(u+1)*y := by
  constructor <;> intro H <;> linear_combination H

def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![4078653605,4628909831,3441514817],
    ![3441514817,4078653605,4628909831],
    ![4628909831,3441514817,4078653605]]

def controlGrid : Fin 3 → Fin 3 → ℤ :=
  let P : G := ⟨2,1⟩
  let B : G := ⟨3,2⟩
  grid ((5*13^8)^2) 0 (P^4*B^12*(star B)^20).im

theorem control_grid :
    (∀ i j, 0<controlRoots i j ∧ (controlRoots i j)^2=controlGrid i j) ∧
    Lines controlGrid (3*(5*13^8)^2) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _

def catalogueP : G := ⟨2,1⟩
def catalogueQ (i : Fin 3) : G := ![⟨8,5⟩,⟨8,5⟩,⟨8,-5⟩] i
def catalogueR (i : Fin 3) : G := ![⟨7747,-4540⟩,⟨7531,116⟩,⟨7741,-2926⟩] i
def catalogueModulus (i : Fin 3) : ℕ := ![47,11,7] i

theorem catalogue_certificates : ∀ i, residueCertificate catalogueP (catalogueQ i) (catalogueR i)
    (catalogueModulus i) := by
  decide +kernel

/-- All three explicit selected triples are excluded, with both free
block heights unrestricted. -/
theorem excluded_catalogue (i : Fin 3) {S T : G} {a b : ℤ} (hs : S≠0) (ht : T≠0)
    (h : ∀ j, projected catalogueP (catalogueQ i) (catalogueR i) S T j=directions a b j) : False :=
  excluded_of_certificate (catalogue_certificates i) hs ht h

#print axioms determinant_form
#print axioms slope_relation
#print axioms control_grid
#print axioms excluded_catalogue
#print axioms projected_word
#print axioms corner_phase_divides
#print axioms edge_component_equations
#print axioms edge_two_is_fourth
#print axioms excluded_small_edge
#print axioms distinct_row_types
#print axioms reduced_minor
#print axioms tangent_anchor

end MagicSquareCenter.Witness.FivePrimeTwoStars
