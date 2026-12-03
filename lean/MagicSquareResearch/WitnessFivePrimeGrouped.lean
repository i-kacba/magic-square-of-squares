import MagicSquareResearch.WitnessOneStarRankFour
import MagicSquareResearch.ThreePrimeLayoutContent

/-! A primitive composite row in the all-extreme class 0. -/
namespace MagicSquareCenter.Witness.FivePrimeGrouped

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant errors determinant_needed)

private def side (z : G) (pos : Bool) : G := if pos then z else star z

theorem grouped_extreme (P Q : G) (pos : Bool) :
    (side (P*Q) pos)^2=(side P pos)^2*(side Q pos)^2 := by
  cases pos <;> simp [side,star_mul,mul_pow,mul_comm]

/-- Pre-conjugate either row before applying this theorem if its pattern
is the global complement of the other row's pattern. -/
theorem primitive_grouped {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : p%2=1) (oq : q%2=1) (pq : p≠q) {P Q : G}
    (NP : normZ P=p) (NQ : normZ Q=q) :
    EFEComposite.Primitive (P*Q) ∧ normZ (P*Q)=(p:ℤ)*q := by
  have Pp : EFEComposite.Primitive P := by simpa using FullPrime.primitive_gaussian_power hp op NP 1
  have Qp : EFEComposite.Primitive Q := by simpa using FullPrime.primitive_gaussian_power hq oq NQ 1
  refine ⟨EFEComposite.primitive_mul Pp Qp ?_,by rw [normZ_mul,NP,NQ]⟩
  simpa only [NP,NQ,Int.natAbs_natCast] using (Nat.coprime_primes hp hq).mpr pq

/-- This covers the absolute coordinates of all representatives in the
chart 0 ≤ y < x for the two initial grouped norms. -/
theorem small_grouped_norm_chart {x y : ℕ} (ord : y<x) (N : x^2+y^2=65 ∨ x^2+y^2=221) :
    (x=7 ∧ y=4) ∨ (x=8 ∧ y=1) ∨ (x=11 ∧ y=10) ∨ (x=14 ∧ y=5) := by
  have X : x<15 := by
    by_contra! hx
    have lo := Nat.pow_le_pow_left hx 2
    norm_num at lo
    rcases N with N|N <;> omega
  have enum : ∀ a b : Fin 15, b.val<a.val →
      (a.val^2+b.val^2=65 ∨ a.val^2+b.val^2=221) →
      (a.val=7 ∧ b.val=4) ∨ (a.val=8 ∧ b.val=1) ∨
      (a.val=11 ∧ b.val=10) ∨ (a.val=14 ∧ b.val=5) := by decide +kernel
  exact enum ⟨x,X⟩ ⟨y,by omega⟩ ord N

def raw (A B C D : G) : Fin 4 → G :=
  ![A^2*B^2*C^2*D^2, A^2*B^2*(star C)^2*D^2,
    A^2*(star B)^2*C^2*D^2, (star A)^2*B^2*C^2*D^2]

def projectionSign : Fin 4 → Bool := ![true,true,true,false]

def projected (A B C D : G) (j : Fin 4) :=
  (signedG (projectionSign j) ((raw A B C D j)^2)).im

def strip (A B Z : G) : Fin 4 → G :=
  ![A^4*B^4*Z,A^4*B^4*star Z,A^4*(star B)^4*Z,-((star A)^4*B^4*Z)]

theorem projected_word (A B C D : G) (j : Fin 4) :
    projected A B C D j=(D^4*strip A B (C^4) j).im := by
  apply congrArg Zsqrtd.im
  fin_cases j <;> simp [raw,strip,projectionSign,signedG,mul_pow,←pow_mul,star_pow] <;> ring

/-- An exact common-support control for the same signed layout. -/
theorem grouped_anchor (A : G) (j : Fin 4) :
    projected A A A ((star A)^3) j=directions 0 (A^8*(star A)^16).im j := by
  have h : (A^12*(star A)^12).im=0 := by
    have e : star (A^12*(star A)^12)=A^12*(star A)^12 := by
      simp only [star_mul,star_pow,star_star]
    have I := congrArg Zsqrtd.im e
    rw [Zsqrtd.im_star] at I
    omega
  rw [projected_word]
  fin_cases j
  · have E : (((star A)^3)^4*strip A A (A^4) 0)=A^12*(star A)^12 := by
      simp [strip,←pow_mul]; ring
    change ((((star A)^3)^4)*strip A A (A^4) 0).im=_
    rw [E,h]
    rfl
  · have E : (((star A)^3)^4*strip A A (A^4) 1)=A^8*(star A)^16 := by
      simp [strip,←pow_mul,star_pow]; ring
    change ((((star A)^3)^4)*strip A A (A^4) 1).im=_
    rw [E]
    rfl
  · have E : (((star A)^3)^4*strip A A (A^4) 2)=A^8*(star A)^16 := by
      simp [strip,←pow_mul]; ring
    change ((((star A)^3)^4)*strip A A (A^4) 2).im=_
    rw [E]
    simp [directions]
  · have E : (((star A)^3)^4*strip A A (A^4) 3)=-(A^8*(star A)^16) := by
      simp [strip,←pow_mul]; ring
    change ((((star A)^3)^4)*strip A A (A^4) 3).im=_
    rw [E,Zsqrtd.im_neg]
    simp [directions]

private theorem strip_linear (A B Z : G) :
    strip A B Z=fun j => (Z.re:G)*strip A B 1 j+(Z.im:G)*strip A B ⟨0,1⟩ j := by
  funext j
  fin_cases j <;> ext <;>
    simp [strip,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add] <;> ring

def aCoef (A B : G) : ℤ := area (errors (strip A B 1)).1 (errors (strip A B 1)).2

def bCoef (A B : G) : ℤ :=
  area (errors (strip A B 1)).1 (errors (strip A B ⟨0,1⟩)).2 +
    area (errors (strip A B ⟨0,1⟩)).1 (errors (strip A B 1)).2

def cCoef (A B : G) : ℤ := area (errors (strip A B ⟨0,1⟩)).1 (errors (strip A B ⟨0,1⟩)).2

theorem determinant_form (A B Z : G) :
    determinant (strip A B Z)=aCoef A B*Z.re^2+bCoef A B*Z.re*Z.im+cCoef A B*Z.im^2 := by
  rw [strip_linear]
  exact OneStarRankFour.determinant_quadratic _ _ Z.re Z.im

/-- The two circles for the normalized phase have quartic discriminant. -/
theorem quartic_intersection (a l : ℚ) :
    let k := 1-2*a*l+2*a*l^2
    4*k-(1+k-(1+l)^2)^2 =
      (1-l)*(1-(2*a-1)*l)*(3+(4+2*a)*l+(1-2*a)*l^2) := by
  dsimp
  ring

/-- At a smooth seed with square root v, matching through quadratic
order leaves a linear residual factor after removing the triple root. -/
theorem osculation_factor (v a b f₃ f₄ t : ℚ) :
    (v+a*t+b*t^2)^2-(v^2+2*v*a*t+(a^2+2*v*b)*t^2+f₃*t^3+f₄*t^4) =
      t^3*((2*a*b-f₃)+(b^2-f₄)*t) := by ring

/-- A nonzero residual coefficient constructs an exact fourth intersection. -/
theorem osculation_point (v a b f₃ f₄ : ℚ) (ne : b^2≠f₄) :
    let t := (f₃-2*a*b)/(b^2-f₄)
    (v+a*t+b*t^2)^2=v^2+2*v*a*t+(a^2+2*v*b)*t^2+f₃*t^3+f₄*t^4 := by
  dsimp
  apply sub_eq_zero.mp
  rw [osculation_factor]
  have N : b^2-f₄≠0 := sub_ne_zero.mpr ne
  apply mul_eq_zero_of_right
  rw [mul_div_cancel₀ _ N]
  ring

/-- The three columns in which the grouped block has the same sign
force two nonzero fourth powers differing by 1. -/
theorem component_fourth_sum {p : ℕ} [Fact p.Prime] {A B C D : G} {a b : ℤ}
    (f : G →+* ZMod p) (kill : f A=0)
    (ua : f (star A)≠0) (ub : f (star B)≠0) (uc : f (star C)≠0) (ud : f (star D)≠0)
    (vb : f B≠0) (vc : f C≠0)
    (h : ∀ j, projected A B C D j=directions a b j) :
    ∃ x y : ZMod p, x≠0 ∧ y≠0 ∧ x^4+1=y^4 := by
  let K := f (star A)^4*f (star B)^4*f (star C)^4*f (star D)^4
  let x := f C / f (star C)
  let y := f B / f (star B)
  have nz : K≠0 := by
    dsimp [K]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ua) (pow_ne_zero 4 ub))
      (pow_ne_zero 4 uc)) (pow_ne_zero 4 ud)
  have h₀ : offset (raw A B C D 0)=a := by
    simpa [projected,offset,projectionSign,signedG,directions] using h 0
  have h₁ : offset (raw A B C D 1)=b := by
    simpa [projected,offset,projectionSign,signedG,directions] using h 1
  have h₂ : offset (raw A B C D 2)=a+b := by
    simpa [projected,offset,projectionSign,signedG,directions] using h 2
  have E : diff f (raw A B C D 2)=diff f (raw A B C D 0)+diff f (raw A B C D 1) := by
    rw [diff_eq,diff_eq,diff_eq,h₀,h₁,h₂,Int.cast_add,mul_add]
  have A0 : diff f (raw A B C D 0)= -K := by
    simp [raw,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,←pow_mul,kill,K]
    ring
  have B1 : diff f (raw A B C D 1)= -(x^4*K) := by
    simp [raw,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,←pow_mul,kill,K,x]
    rw [div_pow]
    field_simp [uc]
  have C2 : diff f (raw A B C D 2)= -(y^4*K) := by
    simp [raw,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,←pow_mul,kill,K,y]
    rw [div_pow]
    field_simp [ub]
  rw [A0,B1,C2] at E
  refine ⟨x,y,div_ne_zero vc uc,div_ne_zero vb ub,?_⟩
  apply mul_right_cancel₀ nz
  linear_combination E

theorem prime_factor_fourth_sum {p q r s t : ℕ} {P Q B C D : G} {a b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (odd : p%2=1) (pq : p≠q) (pr : p≠r) (ps : p≠s) (pt : p≠t)
    (NP : normZ P=p) (NQ : normZ Q=q) (NB : normZ B=r) (NC : normZ C=s) (ND : normZ D=t)
    (h : ∀ j, projected (P*Q) B C D j=directions a b j) :
    ∃ x y : ZMod p, x≠0 ∧ y≠0 ∧ x^4+1=y^4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨fp,kp,uP⟩⟩ := component hp odd NP
  let red : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) _
  let f := red.comp fp
  have kill : f P=0 := by
    change red (fp P)=0
    by_contra nz
    have E : (red (fp P))^2=0 := by simpa only [map_pow,map_zero] using congrArg red kp
    exact pow_ne_zero 2 nz E
  have kA : f (P*Q)=0 := by rw [map_mul,kill,zero_mul]
  have uQ := (norm_units hp hq pq NQ fp).2
  have uA : f (star (P*Q))≠0 := by
    simp only [star_mul,map_mul]
    exact mul_ne_zero (uQ.map red).ne_zero (uP.map red).ne_zero
  have uB := norm_units hp hr pr NB fp
  have uC := norm_units hp hs ps NC fp
  have uD := norm_units hp ht pt ND fp
  exact component_fourth_sum f kA uA (uB.2.map red).ne_zero
    (uC.2.map red).ne_zero (uD.2.map red).ne_zero
    (uB.1.map red).ne_zero (uC.1.map red).ne_zero h

private theorem table5 : ¬∃ x y : ZMod 5, x≠0 ∧ y≠0 ∧ x^4+1=y^4 := by decide +kernel
private theorem table13 : ¬∃ x y : ZMod 13, x≠0 ∧ y≠0 ∧ x^4+1=y^4 := by decide +kernel
private theorem table17 : ¬∃ x y : ZMod 17, x≠0 ∧ y≠0 ∧ x^4+1=y^4 := by decide +kernel

/-- Every free block is excluded when either grouped prime is 5, 13 or 17.
Use the factor of interest as P, since multiplication is commutative. -/
theorem excluded_small_grouped {p q r s t : ℕ} {P Q B C D : G} {a b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (small : p=5 ∨ p=13 ∨ p=17) (pq : p≠q) (pr : p≠r) (ps : p≠s) (pt : p≠t)
    (NP : normZ P=p) (NQ : normZ Q=q) (NB : normZ B=r) (NC : normZ C=s) (ND : normZ D=t)
    (h : ∀ j, projected (P*Q) B C D j=directions a b j) : False := by
  have od : p%2=1 := by rcases small with rfl|rfl|rfl <;> decide
  have E := prime_factor_fourth_sum hp hq hr hs ht od pq pr ps pt NP NQ NB NC ND h
  rcases small with rfl|rfl|rfl
  · exact table5 E
  · exact table13 E
  · exact table17 E


/-- A nonzero rational projective root of an integral quadratic with
nonzero leading coefficient makes its discriminant an integer square. -/
theorem square_of_direction {a b c x y : ℤ} (ha : a≠0) (nz : x≠0 ∨ y≠0)
    (e : a*x^2+b*x*y+c*y^2=0) : IsSquare (b^2-4*a*c) := by
  have ny : y≠0 := by
    intro hy
    have nx : x≠0 := nz.resolve_right (fun k => k hy)
    exact (mul_ne_zero ha (pow_ne_zero 2 nx)) (by simpa [hy] using e)
  have I : (2*a*x+b*y)^2=(b^2-4*a*c)*y^2 := by linear_combination 4*a*e
  have J : (2*(a:ℚ)*x+(b:ℚ)*y)^2=((b:ℚ)^2-4*a*c)*(y:ℚ)^2 := by exact_mod_cast I
  have nyq : (y:ℚ)≠0 := by exact_mod_cast ny
  have square : IsSquare (((b^2-4*a*c : ℤ):ℚ)) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(2*(a:ℚ)*x+(b:ℚ)*y)/(y:ℚ),?_⟩
    push_cast
    rw [div_pow]
    exact (eq_div_iff (pow_ne_zero 2 nyq)).mpr J.symm
  have H := (Rat.isSquare_iff.mp square).1
  rwa [Rat.num_intCast] at H

def residueCertificate (A B : G) (m : ℕ) : Prop :=
  (aCoef A B ≠ 0) ∧ (0 < m) ∧ (∀ t : Fin m,
    (t.val : ZMod m)^2 ≠ ((bCoef A B^2 - 4*aCoef A B*cCoef A B : ℤ) : ZMod m))

instance (A B : G) (m : ℕ) : Decidable (residueCertificate A B m) := by
  unfold residueCertificate
  infer_instance

/-- A residue certificate excludes both free blocks, with no primitivity
or norm assumption required on the two nonzero free generators. -/
theorem exclusion_of_certificate {A B C D : G} {a b : ℤ} {m : ℕ}
    (cert : residueCertificate A B m) (hc : C≠0) (hd : D≠0)
    (aligned : ∀ j, projected A B C D j=directions a b j) : False := by
  obtain ⟨leading,pos,table⟩ := cert
  let Z := C^4
  have nz : Z.re≠0 ∨ Z.im≠0 := by
    by_contra! h
    apply pow_ne_zero 4 hc
    ext
    · exact h.1
    · exact h.2
  have align := determinant_needed (W:=D^4) (pow_ne_zero 4 hd)
    (fun j => (projected_word A B C D j).symm.trans (aligned j))
  change determinant (strip A B Z)=0 at align
  rw [determinant_form A B Z] at align
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp (square_of_direction leading nz align)
  letI : NeZero m := ⟨Nat.ne_of_gt pos⟩
  let q : ZMod m := u
  have Q : ((bCoef A B^2-4*aCoef A B*cCoef A B:ℤ):ZMod m)=q^2 := by
    simpa only [q,Int.cast_pow] using congrArg (fun z : ℤ => (z:ZMod m)) hu
  apply table ⟨q.val,q.val_lt⟩
  simpa only [ZMod.natCast_zmod_val] using Q.symm

/-- The selected norm has exactly the two absolute coordinate pairs in
the normal chart, with conjugation left free. -/
theorem norm_1769_chart {x y : ℕ} (ord : y<x) (N : x^2+y^2=1769) :
    (x=37 ∧ y=20) ∨ (x=40 ∧ y=13) := by
  have X : x<43 := by
    by_contra! hx
    have lo := Nat.pow_le_pow_left hx 2
    norm_num at lo
    omega
  have Y : 30≤x := by
    by_contra! hx
    have lo := Nat.pow_le_pow_left (by omega : x≤29) 2
    have hi := Nat.pow_le_pow_left (by omega : y≤29) 2
    norm_num at lo hi
    omega
  have enum : ∀ a : Fin 13, ∀ b : Fin 43, b.val<a.val+30 →
      (a.val+30)^2+b.val^2=1769 →
      (a.val+30=37 ∧ b.val=20) ∨ (a.val+30=40 ∧ b.val=13) := by decide +kernel
  let a : Fin 13 := ⟨x-30,by omega⟩
  let b : Fin 43 := ⟨y,by omega⟩
  have aEq : a.val+30=x := by dsimp [a]; omega
  have bEq : b.val=y := rfl
  simpa only [aEq,bEq] using enum a b (by simpa only [aEq,bEq] using ord)
    (by simpa only [aEq,bEq] using N)

def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![75418890625,102266230625,30292510625],
    ![30292510625,75418890625,102266230625],
    ![102266230625,30292510625,75418890625]]

def controlGrid : Fin 3 → Fin 3 → ℤ :=
  let A : G := ⟨8,1⟩
  grid (65^12) 0 (A^8*(star A)^16).im

/-- All nine physical squares and all eight magic lines of the repeated
control. The offset zero in the first corner forces repeated fields. -/
theorem control_grid :
    (∀ i j, 0<controlRoots i j ∧ (controlRoots i j)^2=controlGrid i j) ∧
    Lines controlGrid (3*65^12) := by
  constructor
  · decide +kernel
  · exact grid_lines _ _ _


def listedPair : Fin 10 → G × G :=
  ![(⟨37,-20⟩,⟨90,19⟩),(⟨37,-20⟩,⟨109,-54⟩),
    (⟨37,20⟩,⟨90,-19⟩),(⟨37,20⟩,⟨109,54⟩),
    (⟨40,-13⟩,⟨44,19⟩),(⟨40,-13⟩,⟨71,-36⟩),(⟨40,-13⟩,⟨154,141⟩),
    (⟨40,13⟩,⟨44,-19⟩),(⟨40,13⟩,⟨71,36⟩),(⟨40,13⟩,⟨154,-141⟩)]

def listedModulus : Fin 10 → ℕ := ![43,19,43,19,31,31,31,31,31,31]

/-- Every pair in the explicit ten-element list has an exact certificate. -/
theorem listed_certificates : ∀ i, residueCertificate (listedPair i).1 (listedPair i).2
    (listedModulus i) := by
  decide +kernel

theorem excluded_listed_pairs (i : Fin 10) {C D : G} {a b : ℤ}
    (hc : C≠0) (hd : D≠0)
    (h : ∀ j, projected (listedPair i).1 (listedPair i).2 C D j=directions a b j) :
    False := exclusion_of_certificate (listed_certificates i) hc hd h

#print axioms excluded_listed_pairs
#print axioms control_grid
#print axioms norm_1769_chart
#print axioms exclusion_of_certificate
#print axioms grouped_extreme
#print axioms primitive_grouped
#print axioms small_grouped_norm_chart
#print axioms grouped_anchor
#print axioms determinant_form
#print axioms quartic_intersection
#print axioms osculation_point
#print axioms excluded_small_grouped

end MagicSquareCenter.Witness.FivePrimeGrouped
