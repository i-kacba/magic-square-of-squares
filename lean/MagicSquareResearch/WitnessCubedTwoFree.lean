import MagicSquareResearch.ThreeBlockBinaryWords
import MagicSquareResearch.WitnessOneStarRankFour

/-! Two unrestricted extreme rows at a cubed Gaussian block. -/
namespace MagicSquareCenter.Witness.CubedTwoFree

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant determinant_needed errors)

def cubedPart (p : G) (t : ℕ) : G := (Physical.block p 6 t)^2

def stripped (p Z : G) (t : ℕ) (q : Bool) := cubedPart p t * side q Z

def rawWord (p q r : G) (t i j : ℕ) : G :=
  Physical.block p 6 t * Physical.block q 2 i * Physical.block r 2 j

theorem rawWord_eq (p q r : G) (t i j : ℕ) :
    rawWord p q r t i j = ThreeBlock.fullWord ![p,q,r] ![3,1,1] ![t,i,j] := rfl

theorem oriented_word (p q r : G) (t : ℕ) (s : Bool) :
    r^4*stripped p (q^4) t s = (rawWord p q r t (if s then 2 else 0) 2)^2 := by
  cases s <;> simp [stripped,rawWord,cubedPart,Physical.block,side,mul_pow,←pow_mul,star_pow] <;> ring

private theorem flipBlock (z : G) {n k : ℕ} (h : k≤n) :
    star (Physical.block z n k) = Physical.block z n (n-k) := by
  simp [Physical.block,star_mul,show n-(n-k)=k by omega]

private theorem flip_word (p q r : G) {t i j : ℕ} (ht : t≤6) (hi : i≤2) (hj : j≤2) :
    star (rawWord p q r t i j) = rawWord p q r (6-t) (2-i) (2-j) := by
  simp only [rawWord,star_mul,flipBlock p ht,flipBlock q hi,flipBlock r hj]
  ac_rfl

theorem orient_projection (p q r : G) {t i j : ℕ} (ht : t≤6)
    (hi : i=0 ∨ i=2) (hj : j=0 ∨ j=2) :
    ∃ k : ℕ, (k=t ∨ k=6-t) ∧ ∃ s : Bool,
      |(r^4*stripped p (q^4) k s).im|=|offset (rawWord p q r t i j)| := by
  have flip := flip_word p q r ht (by omega : i≤2) (by omega : j≤2)
  have absflip : |offset (rawWord p q r (6-t) (2-i) (2-j))| =
      |offset (rawWord p q r t i j)| := by
    rw [←flip]
    simp [offset,←star_pow,Zsqrtd.im_star]
  rcases hj with rfl|rfl <;> rcases hi with rfl|rfl
  · exact ⟨6-t,Or.inr rfl,true,by simpa [oriented_word,offset] using absflip⟩
  · exact ⟨6-t,Or.inr rfl,false,by simpa [oriented_word,offset] using absflip⟩
  · exact ⟨t,Or.inl rfl,false,by rw [oriented_word]; rfl⟩
  · exact ⟨t,Or.inl rfl,true,by rw [oriented_word]; rfl⟩

theorem projected_determinant {p q r : G} {t : Fin 4 → ℕ} {u : Fin 4 → Bool} {a b : ℤ}
    (nz : r≠0) (h : ∀ j, |(r^4*stripped p (q^4) (t j) (u j)).im|=|directions a b j|) :
    ∃ s : Fin 4 → Bool,
      determinant (fun j => signedG (s j) (stripped p (q^4) (t j) (u j)))=0 := by
  have pick (j : Fin 4) : ∃ s : Bool,
      (r^4*signedG s (stripped p (q^4) (t j) (u j))).im=directions a b j := by
    rcases abs_eq_abs.mp (h j) with H|H
    · exact ⟨true,by simpa [signedG] using H⟩
    · exact ⟨false,by simpa [signedG,mul_neg,Zsqrtd.im_neg] using congrArg Neg.neg H⟩
  choose s hs using pick
  exact ⟨s,determinant_needed (pow_ne_zero _ nz) hs⟩

theorem linear_stripped (p : G) (t : ℕ) (s : Bool) (x y : ℤ) :
    stripped p ⟨x,y⟩ t s = (x:G)*stripped p 1 t s+(y:G)*stripped p ⟨0,1⟩ t s := by
  have E : (⟨x,y⟩:G)=(x:G)*1+(y:G)*⟨0,1⟩ := by
    ext <;> simp [Zsqrtd.re_add,Zsqrtd.im_add]
  rw [E]
  cases s <;> simp only [stripped,side,Bool.false_eq_true,if_false,if_true,
    star_add,star_mul,star_intCast,star_one] <;> ring

theorem stripped_determinant_quadratic (p : G) (t : Fin 4 → ℕ) (u s : Fin 4 → Bool) (x y : ℤ) :
    let V (Z : G) (j : Fin 4) := signedG (s j) (stripped p Z (t j) (u j))
    let P := errors (V 1)
    let Q := errors (V ⟨0,1⟩)
    determinant (V ⟨x,y⟩) = area P.1 P.2*x^2 +
      (area P.1 Q.2+area Q.1 P.2)*x*y + area Q.1 Q.2*y^2 := by
  dsimp only
  have E (j : Fin 4) : signedG (s j) (stripped p ⟨x,y⟩ (t j) (u j)) =
      (x:G)*signedG (s j) (stripped p 1 (t j) (u j)) +
      (y:G)*signedG (s j) (stripped p ⟨0,1⟩ (t j) (u j)) := by
    rw [linear_stripped]
    cases s j <;> simp [signedG]
    all_goals ring
  simp only [E]
  exact OneStarRankFour.determinant_quadratic _ _ x y

/-- A pair of identically zero determinant polynomials requires each split
group to have parallel differences. Evaluate each polynomial at 1 and i. -/
theorem double_identity_areas (A B C D : G)
    (h : ∀ Z : G, area (A*Z+B*star Z) (C*Z+D*star Z)=0)
    (k : ∀ Z : G, area (A*Z+star B*star Z) (C*Z+star D*star Z)=0) :
    area A C=0 ∧ area B D=0 := by
  have h₀ := h 1
  have h₁ := h ⟨0,1⟩
  have k₀ := k 1
  have k₁ := k ⟨0,1⟩
  simp [area,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.im_star] at h₀ h₁ k₀ k₁ ⊢
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left (by decide : (4:ℤ)≠0)
    linear_combination h₀+h₁+k₀+k₁
  · apply (mul_eq_zero.mp ?_).resolve_left (by decide : (4:ℤ)≠0)
    linear_combination h₀+h₁-k₀-k₁

theorem double_identity_cross (A B C D : G)
    (h : ∀ Z : G, area (A*Z+B*star Z) (C*Z+D*star Z)=0)
    (k : ∀ Z : G, area (A*Z+star B*star Z) (C*Z+star D*star Z)=0) :
    B*C=D*A := by
  obtain ⟨ac,bd⟩ := double_identity_areas A B C D h k
  have k₀ := k 1
  have k₁ := k ⟨1,1⟩
  ext <;> simp [area,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,
    Zsqrtd.im_star] at k₀ k₁ ac bd ⊢
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (by decide : (2:ℤ)≠0)
    linear_combination k₁-2*ac+2*bd
  · linear_combination k₀-ac+bd

private abbrev F := ZMod 7

private def reduce (z : G) : F × F := (z.re,z.im)

private def product (a b : F × F) : F × F :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

private def conjugate (a : F × F) : F × F := (a.1,-a.2)

private def pow (a : F × F) : ℕ → F × F
  | 0 => (1,0)
  | n+1 => product (pow a n) a

private theorem reduce_mul (a b : G) : reduce (a*b)=product (reduce a) (reduce b) := by
  simp [reduce,product,Zsqrtd.re_mul,Zsqrtd.im_mul,sub_eq_add_neg]

private theorem reduce_star (a : G) : reduce (star a)=conjugate (reduce a) := by
  simp [reduce,conjugate,Zsqrtd.im_star]

private theorem reduce_pow (a : G) (n : ℕ) : reduce (a^n)=pow (reduce a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,reduce_mul,ih,pow]

private def axis (v neg : Bool) (k : F) : F × F :=
  let m := if neg then -k else k
  if v then (0,m) else (m,0)

private theorem axis_prod (v w s t : Bool) (k l : F) :
    product (axis v s k) (axis w t l)=axis (v ^^ w) (s ^^ t ^^ (v && w)) (k*l) := by
  cases v <;> cases w <;> cases s <;> cases t <;> simp [axis,product]

private theorem axis_conj (v s : Bool) (k : F) :
    conjugate (axis v s k)=axis v (s ^^ v) k := by
  cases v <;> cases s <;> simp [axis,conjugate]

private def cubedPartMod (a : F × F) (t : ℕ) : F × F :=
  pow (product (pow a t) (pow (conjugate a) (6-t))) 2

private theorem reduce_cubedPart (p : G) (t : ℕ) :
    reduce (cubedPart p t)=cubedPartMod (reduce p) t := by
  simp only [cubedPart,cubedPartMod,Physical.block,reduce_pow,reduce_mul,reduce_star]

private theorem cubed_axis_table : ∀ x y : F, (x,y)≠(0,0) → (pow (x,y) 4).1=0 →
    (∀ t : Fin 7, (t=0 ∨ t=6) → ∃ s : Bool, cubedPartMod (x,y) t.val=axis true s 1) ∧
    (∀ t : Fin 7, (t=1 ∨ t=5) → ∃ s : Bool, cubedPartMod (x,y) t.val=axis false s 1) := by
  decide +kernel

private theorem fourth_axis_table : ∀ x y : F, (x,y)≠(0,0) →
    ∃ (v s : Bool) (k : F), k≠0 ∧ pow (x,y) 4=axis v s k := by
  decide +kernel

private def Allowed (v : Bool) (k x : F) : Prop := if v then x=k ∨ x= -k else x=0

private theorem allowed_neg (v : Bool) (k x : F) : Allowed v k (-x) ↔ Allowed v k x := by
  cases v <;> simp [Allowed,neg_eq_iff_eq_neg,or_comm]

private theorem axis_im {z : G} {v s : Bool} {k : F} (h : reduce z=axis v s k) :
    Allowed v k (z.im:F) := by
  have I := congrArg Prod.snd h
  cases v <;> cases s <;> simp_all [reduce,axis,Allowed]

private theorem edge_table : ∀ (v t : Bool) (k x y : F), k≠0 →
    Allowed v k x → Allowed v k y →
    Allowed (v ^^ t) k (x+y) → Allowed (v ^^ !t) k (x-y) → False := by
  unfold Allowed
  decide +kernel

/-- For the outer interior indices 1 and 5, a vertical fourth power of the
cubed generator modulo seven excludes a lone interior edge. -/
theorem excluded_mod7 {p q r : G} {t : Fin 4 → ℕ} {s : Fin 4 → Bool} {a b : ℤ}
    (hp : ((p.re:F),(p.im:F))≠(0,0)) (hq : ((q.re:F),(q.im:F))≠(0,0))
    (hr : ((r.re:F),(r.im:F))≠(0,0)) (vp : ((p^4).re:F)=0)
    (h0 : t 0=0 ∨ t 0=6) (h1 : t 1=0 ∨ t 1=6)
    (edge : ((t 2=1 ∨ t 2=5) ∧ (t 3=0 ∨ t 3=6)) ∨
            ((t 2=0 ∨ t 2=6) ∧ (t 3=1 ∨ t 3=5)))
    (align : ∀ j, |(r^4*stripped p (q^4) (t j) (s j)).im|=|directions a b j|) : False := by
  have vp' : (pow (reduce p) 4).1=0 := by rw [←reduce_pow]; exact vp
  obtain ⟨extreme,interior⟩ := cubed_axis_table p.re p.im hp vp'
  obtain ⟨v,u,k,hk,HQ⟩ := fourth_axis_table q.re q.im hq
  obtain ⟨w,z,l,hl,HR⟩ := fourth_axis_table r.re r.im hr
  have Q : reduce (q^4)=axis v u k := (reduce_pow q 4).trans HQ
  have R : reduce (r^4)=axis w z l := (reduce_pow r 4).trans HR
  let base (b : Bool) := (w ^^ (b ^^ v))
  have L (j : Fin 4) (phase : Bool) (h : ∃ n, reduce (cubedPart p (t j))=axis phase n 1) :
      Allowed (base phase) (l*k) (directions a b j:F) := by
    rcases h with ⟨n,N⟩
    have IQ : ∃ u', reduce (side (s j) (q^4))=axis v u' k := by
      cases h : s j
      · exact ⟨u ^^ v,by simp only [side,Bool.false_eq_true,if_false,reduce_star,Q,axis_conj]⟩
      · exact ⟨u,by simpa [side,h] using Q⟩
    obtain ⟨u',U⟩ := IQ
    have E : ∃ f, reduce (r^4*stripped p (q^4) (t j) (s j))=axis (base phase) f (l*k) := by
      refine ⟨z ^^ (n ^^ u' ^^ (phase && v)) ^^ (w && (phase ^^ v)),?_⟩
      simp only [stripped,reduce_mul,N,U,R,axis_prod,one_mul,base]
    obtain ⟨f,E⟩ := E
    have J := axis_im E
    rcases abs_eq_abs.mp (align j) with m|m
    · simpa only [m] using J
    · simpa only [m,Int.cast_neg,allowed_neg] using J
  have EX {j : Fin 4} (h : t j=0 ∨ t j=6) : ∃ n, reduce (cubedPart p (t j))=axis true n 1 := by
    rcases h with h|h <;> rw [h,reduce_cubedPart]
    · exact extreme 0 (Or.inl rfl)
    · exact extreme 6 (Or.inr rfl)
  have IN {j : Fin 4} (h : t j=1 ∨ t j=5) : ∃ n, reduce (cubedPart p (t j))=axis false n 1 := by
    rcases h with h|h <;> rw [h,reduce_cubedPart]
    · exact interior 1 (Or.inl rfl)
    · exact interior 5 (Or.inr rfl)
  have B : base false = (base true ^^ true) := by
    cases w <;> cases v <;> decide
  have hK : l*k≠0 := by
    have H : ∀ x y : F, x≠0 → y≠0 → x*y≠0 := by decide +kernel
    exact H l k hl hk
  have A0 : Allowed (base true) (l*k) (a:F) := by simpa [directions] using L 0 true (EX h0)
  have A1 : Allowed (base true) (l*k) (b:F) := by simpa [directions] using L 1 true (EX h1)
  rcases edge with ⟨h2,h3⟩|⟨h2,h3⟩
  · refine edge_table (base true) true _ a b hK A0 A1 ?_ ?_
    · have h := L 2 false (IN h2)
      rw [B] at h
      simpa [directions] using h
    · simpa [directions] using L 3 true (EX h3)
  · refine edge_table (base true) false _ a b hK A0 A1 ?_ ?_
    · simpa [directions] using L 2 true (EX h2)
    · have h := L 3 false (IN h3)
      rw [B] at h
      simpa [directions] using h

/-- The exclusion covers the physical indices before column conjugation. -/
theorem physical_mod7 {p q r : G} {I : ThreeBlock.Indices} {a b : ℤ}
    (hp : ((p.re:F),(p.im:F))≠(0,0)) (hq : ((q.re:F),(q.im:F))≠(0,0))
    (hr : ((r.re:F),(r.im:F))≠(0,0)) (vp : ((p^4).re:F)=0)
    (qExt : ∀ j, I j 1=0 ∨ I j 1=2) (rExt : ∀ j, I j 2=0 ∨ I j 2=2)
    (h0 : I 0 0=0 ∨ I 0 0=6) (h1 : I 1 0=0 ∨ I 1 0=6)
    (edge : ((I 2 0=1 ∨ I 2 0=5) ∧ (I 3 0=0 ∨ I 3 0=6)) ∨
            ((I 2 0=0 ∨ I 2 0=6) ∧ (I 3 0=1 ∨ I 3 0=5)))
    (align : ThreeBlock.Represents ![p,q,r] ![3,1,1] I a b) : False := by
  have b0 : I 0 0≤6 := by omega
  have b1 : I 1 0≤6 := by omega
  have b2 : I 2 0≤6 := by omega
  have b3 : I 3 0≤6 := by omega
  have bound : ∀ j, I j 0≤6 := by
    intro j
    fin_cases j
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  have L (j : Fin 4) : ∃ t : ℕ, (t=I j 0 ∨ t=6-I j 0) ∧ ∃ s : Bool,
      |(r^4*stripped p (q^4) t s).im|=|directions a b j| := by
    obtain ⟨t,ht,s,S⟩ := orient_projection p q r (bound j) (qExt j) (rExt j)
    have E : ![I j 0,I j 1,I j 2] = I j := by
      funext i
      fin_cases i <;> rfl
    rw [rawWord_eq,E] at S
    exact ⟨t,ht,s,S.trans (align j)⟩
  choose t ht s H using L
  have ex (j : Fin 4) (h : I j 0=0 ∨ I j 0=6) : t j=0 ∨ t j=6 := by have E := ht j; omega
  have mid (j : Fin 4) (h : I j 0=1 ∨ I j 0=5) : t j=1 ∨ t j=5 := by have E := ht j; omega
  apply excluded_mod7 hp hq hr vp (ex 0 h0) (ex 1 h1) _ H
  rcases edge with ⟨h2,h3⟩|⟨h2,h3⟩
  · exact Or.inl ⟨mid 2 h2,ex 3 h3⟩
  · exact Or.inr ⟨ex 2 h2,mid 3 h3⟩

private def controlWords (Z : G) (j : Fin 4) : G :=
  stripped ⟨2,1⟩ Z (![3,4,2,0] j) (![true,true,false,false] j)

private def controlRoots : Fin 3 → Fin 3 → ℤ :=
  ![![3125,625,4375],![4375,3125,625],![625,4375,3125]]

theorem recovery_control :
    let c : G := ⟨2,-1⟩
    let d : G := ⟨2,1⟩
    let g := grid 9765625 0 9375000
    c^4=⟨-7,-24⟩ ∧ d^4=⟨-7,24⟩ ∧
    determinant (controlWords 1)= -642660000 ∧
    determinant (controlWords ⟨0,1⟩)= -32340000 ∧
    determinant (controlWords ⟨1,1⟩)= -376677500 ∧
    determinant (controlWords (c^4))=0 ∧
    (∀ j, (d^4*controlWords (c^4) j).im=directions 0 9375000 j) ∧
    (∀ i j, 0<g i j ∧ g i j=(controlRoots i j)^2) ∧
    Lines g 29296875 ∧ g 0 0=g 1 1 := by
  unfold Lines
  decide +kernel

#print axioms rawWord_eq
#print axioms oriented_word
#print axioms orient_projection
#print axioms projected_determinant
#print axioms linear_stripped
#print axioms stripped_determinant_quadratic
#print axioms double_identity_areas
#print axioms double_identity_cross
#print axioms excluded_mod7
#print axioms physical_mod7
#print axioms recovery_control

end MagicSquareCenter.Witness.CubedTwoFree
