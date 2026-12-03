import MagicSquareResearch.WitnessResidualFourBlock

/-! Fourth-power axes modulo seven and one balanced edge. -/
namespace MagicSquareCenter.Witness.OneStarRankFour

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open ThreePrimeResidual.Physical.Binary.FourPrime
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant determinant_needed errors signedWords)

private abbrev F := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def image (z : G) : F × F := (z.re, z.im)

private def axis (vertical neg : Bool) (k : F) : F × F :=
  let m := if neg then -k else k
  if vertical then (0,m) else (m,0)

private def OnAxis (z : G) (v : Bool) (m : F) : Prop := ∃ n, image z = axis v n m

def magnitude7 (z : G) : ZMod 7 := ((z.re:F)^2+(z.im:F)^2)^2

private theorem image_mul (u v : G) : image (u*v) =
    ((image u).1*(image v).1-(image u).2*(image v).2,
     (image u).1*(image v).2+(image u).2*(image v).1) := by
  simp [image,Zsqrtd.re_mul,Zsqrtd.im_mul,sub_eq_add_neg]

private theorem axis_mul {u v : G} {a b : Bool} {r s : F}
    (hu : OnAxis u a r) (hv : OnAxis v b s) : OnAxis (u*v) (a ^^ b) (r*s) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  refine ⟨i ^^ j ^^ (a && b),?_⟩
  rw [image_mul,hi,hj]
  cases a <;> cases b <;> cases i <;> cases j <;> simp [axis]

private theorem axis_star {z : G} {v : Bool} {m : F}
    (h : OnAxis z v m) : OnAxis (star z) v m := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n ^^ v,?_⟩
  have E : image (star z) = ((image z).1,-(image z).2) := by
    simp [image,Zsqrtd.im_star]
  rw [E,hn]
  cases v <;> cases n <;> simp [axis]

private theorem fourth_table : ∀ x y : F, ∃ v n : Bool,
    (x^4-6*x^2*y^2+y^4,4*x*y*(x^2-y^2))=axis v n ((x^2+y^2)^2) := by
  decide +kernel

private theorem fourth_axis (z : G) : ∃ v, OnAxis (z^4) v (magnitude7 z) := by
  have E : image (z^4) =
      ((z.re:F)^4-6*(z.re:F)^2*(z.im:F)^2+(z.im:F)^4,
       4*(z.re:F)*(z.im:F)*((z.re:F)^2-(z.im:F)^2)) := by
    rw [show z^4=(z*z)*(z*z) by ring]
    rw [image_mul,image_mul z z]
    simp only [image]
    congr 1 <;> ring
  simpa only [E,OnAxis,magnitude7] using fourth_table z.re z.im

private theorem axis_vertical {z : G} (hr : ((z^4).re:F)=0) (hn : magnitude7 z ≠ 0) :
    OnAxis (z^4) true (magnitude7 z) := by
  obtain ⟨v,n,h⟩ := fourth_axis z
  cases v
  · have E := congrArg Prod.fst h
    cases n <;> simp [image,axis,hr,hn,Ne.symm hn] at E
  · exact ⟨n,h⟩

private theorem part_axis (z : G) (d : Digit) {v : Bool} (h : OnAxis (z^4) v (magnitude7 z)) :
    OnAxis ((part z d)^2) (if d=1 then false else v) (magnitude7 z) := by
  fin_cases d
  · simpa [part,←pow_mul,star_pow] using axis_star h
  · refine ⟨false,?_⟩
    change image ((z*star z)^2) = axis false false (magnitude7 z)
    rw [show (z*star z)^2=(z*star z)*(z*star z) by ring]
    rw [image_mul,image_mul z (star z)]
    simp only [image,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg,
      axis,magnitude7,Bool.false_eq_true,if_false]
    congr 1 <;> ring
  · simpa [part,←pow_mul] using h

private def Allowed (v : Bool) (m x : F) : Prop := if v then x=m ∨ x= -m else x=0

private theorem allowed_neg (v : Bool) (m x : F) : Allowed v m (-x) ↔ Allowed v m x := by
  cases v <;> simp [Allowed,neg_eq_iff_eq_neg,or_comm]

private theorem offset_allowed {z : G} {v : Bool} {m : F} {d : ℤ}
    (h : OnAxis (z^2) v m) (ha : |offset z|=|d|) : Allowed v m (d:F) := by
  obtain ⟨n,E⟩ := h
  have O : Allowed v m (offset z : F) := by
    have I := congrArg Prod.snd E
    cases v <;> cases n <;> simp_all [image,axis,Allowed,offset]
  rcases abs_eq_abs.mp ha with h|h
  · simpa only [h] using O
  · simpa only [h,Int.cast_neg,allowed_neg] using O

private theorem edge_table : ∀ (v t : Bool) (k x y : F), k≠0 →
    Allowed v k x → Allowed v k y →
    Allowed (v ^^ t) k (x+y) → Allowed (v ^^ !t) k (x-y) → False := by
  unfold Allowed
  decide +kernel

/-- If the starred block has vertical fourth power modulo 7, a single
balanced entry on an edge cannot satisfy both edge equations. The other
three blocks and every nonstar digit are arbitrary. -/
theorem excluded_edge_star_mod7 {a : Fin 4 → G} {M : Signature} {x y : ℤ}
    (aligned : Aligned a M x y) (vertical : (((a 0)^4).re:F)=0)
    (unit : ∀ i, magnitude7 (a i)≠0)
    (full : ∀ j (i : Fin 3), M j i.succ≠1)
    (c0 : M 0 0≠1) (c1 : M 1 0≠1)
    (edge : (M 2 0=1 ∧ M 3 0≠1) ∨ (M 2 0≠1 ∧ M 3 0=1)) : False := by
  have A := axis_vertical vertical (unit 0)
  obtain ⟨b,B⟩ := fourth_axis (a 1)
  obtain ⟨c,C⟩ := fourth_axis (a 2)
  obtain ⟨d,D⟩ := fourth_axis (a 3)
  let K := ((magnitude7 (a 0)*magnitude7 (a 1))*magnitude7 (a 2))*magnitude7 (a 3)
  have hK : K≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (unit 0) (unit 1)) (unit 2)) (unit 3)
  have L (j : Fin 4) :
      Allowed ((((if M j 0=1 then false else true) ^^ b) ^^ c) ^^ d) K (directions x y j:F) := by
    apply offset_allowed _ (aligned j)
    have H := axis_mul (axis_mul (axis_mul (part_axis (a 0) (M j 0) A)
      (part_axis (a 1) (M j 1) B)) (part_axis (a 2) (M j 2) C)) (part_axis (a 3) (M j 3) D)
    have N1 : M j 1≠1 := full j 0
    have N2 : M j 2≠1 := full j 1
    have N3 : M j 3≠1 := full j 2
    simpa only [FourPrime.word,Fin.prod_univ_four,mul_pow,N1,N2,N3,if_false,K] using H
  let v := ((true ^^ b) ^^ c) ^^ d
  have T : (((false ^^ b) ^^ c) ^^ d) = (v ^^ true) := by
    cases b <;> cases c <;> cases d <;> decide
  have L0 : Allowed v K (x:F) := by simpa [c0,directions,v] using L 0
  have L1 : Allowed v K (y:F) := by simpa [c1,directions,v] using L 1
  rcases edge with ⟨e2,e3⟩|⟨e2,e3⟩
  · refine edge_table v true K x y hK L0 L1 ?_ ?_
    · have h := L 2
      rw [if_pos e2,T] at h
      simpa [directions] using h
    · simpa [e3,directions,v] using L 3
  · refine edge_table v false K x y hK L0 L1 ?_ ?_
    · simpa [e2,directions,v] using L 2
    · have h := L 3
      rw [if_pos e3,T] at h
      simpa [directions] using h

def strip (a b : G) (v : Col) (Z : G) : G :=
  side (v 3 == 2) ((part a (v 0))^2*(part b (v 1))^2*side (v 2 == 2) Z)

private theorem full_part_pow (z : G) (d : Digit) (h : d≠1) :
    (part z d)^2=side (d == 2) (z^4) := by
  fin_cases d <;> simp_all [part,side,←pow_mul,star_pow]

theorem strip_word (a b c d : G) (v : Col) (hc : v 2≠1) (hd : v 3≠1) :
    d^4*strip a b v (c^4)=side (v 3 == 2) ((FourPrime.word ![a,b,c,d] v)^2) := by
  rw [FourPrime.word,Fin.prod_univ_four]
  change d^4*strip a b v (c^4)=side (v 3 == 2)
    ((part a (v 0)*part b (v 1)*part c (v 2)*part d (v 3))^2)
  simp only [mul_pow]
  rw [full_part_pow c (v 2) hc,full_part_pow d (v 3) hd]
  cases h : (v 3 == 2) <;>
    simp only [strip,side,h,Bool.false_eq_true,if_false,if_true,star_mul,star_star]
  all_goals ring

theorem aligned_determinant {a b c d : G} {M : Signature} {x y : ℤ}
    (hc : ∀ j, M j 2≠1) (hd : ∀ j, M j 3≠1) (nonzero : d≠0)
    (aligned : Aligned ![a,b,c,d] M x y) :
    ∃ s : Fin 4 → Bool, determinant (signedWords (fun j => strip a b (M j) (c^4)) id s)=0 := by
  let B j := strip a b (M j) (c^4)
  have absproj (j : Fin 4) : |(d^4*B j).im|=|directions x y j| := by
    rw [show B j=strip a b (M j) (c^4) from rfl,strip_word a b c d (M j) (hc j) (hd j)]
    cases h : (M j 3 == 2) <;>
      simpa only [side,h,Bool.false_eq_true,if_false,if_true,Zsqrtd.im_star,abs_neg,offset] using aligned j
  have proj (j : Fin 4) : ∃ t : Bool, (d^4*signedG t (B j)).im=directions x y j := by
    rcases abs_eq_abs.mp (absproj j) with H|H
    · exact ⟨true,by simpa [signedG] using H⟩
    · exact ⟨false,by simpa [signedG,mul_neg,Zsqrtd.im_neg] using congrArg Neg.neg H⟩
  choose s hs using proj
  exact ⟨s,determinant_needed (B:=signedWords B id s) (pow_ne_zero _ nonzero) hs⟩

theorem determinant_quadratic (P Q : Fin 4 → G) (x y : ℤ) :
    determinant (fun j => (x:G)*P j+(y:G)*Q j) =
    area (errors P).1 (errors P).2*x^2 +
    (area (errors P).1 (errors Q).2+area (errors Q).1 (errors P).2)*x*y +
    area (errors Q).1 (errors Q).2*y^2 := by
  simp [determinant,errors,area,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub,
    Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

theorem strip_linear (a b : G) (v : Col) (x y : ℤ) :
    strip a b v ⟨x,y⟩=(x:G)*strip a b v 1+(y:G)*strip a b v ⟨0,1⟩ := by
  have E : (⟨x,y⟩:G)=(x:G)*1+(y:G)*⟨0,1⟩ := by
    ext <;> simp [Zsqrtd.re_add,Zsqrtd.im_add]
  rw [E]
  cases h : (v 2 == 2) <;> cases k : (v 3 == 2) <;>
    simp only [strip,side,h,k,Bool.false_eq_true,if_false,if_true,
      star_add,star_mul,star_star,star_intCast,star_one] <;> ring

private def controlSignature : Signature := ![![0,0,0,0],![1,0,0,0],![0,0,0,2],![0,0,2,0]]

private def controlWords (Z : G) : Fin 4 → G :=
  signedWords (fun j => strip ⟨3,-4⟩ ⟨3,4⟩ (controlSignature j) Z) id ![true,true,true,false]

private def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![15625,19375,10625],![10625,15625,19375],![19375,10625,15625]]

theorem recovery_control :
    let c : G := ⟨2,-1⟩
    let d : G := ⟨2,1⟩
    let g := grid 244140625 0 (-131250000)
    c^4=⟨-7,-24⟩ ∧ d^4=⟨-7,24⟩ ∧
    determinant (controlWords 1)=164062500000 ∧
    determinant (controlWords ⟨0,1⟩)=164062500000 ∧
    determinant (controlWords ⟨1,1⟩)= -282226562500 ∧
    determinant (controlWords (c^4))=0 ∧
    (errors (controlWords (c^4))).1≠0 ∧
    (errors (controlWords (c^4))).2≠0 ∧
    (∀ j, (d^4*controlWords (c^4) j).im=directions 0 (-131250000) j) ∧
    (∀ i j, 0<g i j ∧ g i j=(controlRoots i j)^2) ∧
    Lines g 732421875 ∧ g 0 0=g 1 1 := by
  unfold Lines
  decide +kernel

#print axioms strip_word
#print axioms aligned_determinant
#print axioms determinant_quadratic
#print axioms strip_linear
#print axioms recovery_control
#print axioms excluded_edge_star_mod7

end MagicSquareCenter.Witness.OneStarRankFour
