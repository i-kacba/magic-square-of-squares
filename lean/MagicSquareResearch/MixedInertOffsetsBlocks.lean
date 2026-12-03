import MagicSquareResearch.SquarefreeDoublePair

/-! Fourth-power axes of the two balanced and two full Gaussian blocks. -/
namespace MagicSquareCenter.MixedInertOffsets

open ThreePrimeResidual ThreePrimeResidual.Physical.Binary SquarefreeDoublePair

private abbrev F := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def image (z : G) : F × F := (z.re,z.im)

private theorem image_mul (u v : G) : image (u*v) =
    ((image u).1*(image v).1-(image u).2*(image v).2,
     (image u).1*(image v).2+(image u).2*(image v).1) := by
  simp [image,Zsqrtd.re_mul,Zsqrtd.im_mul,sub_eq_add_neg]

private def axis (vertical neg : Bool) (k : F) : F × F :=
  let m := if neg then -k else k
  if vertical then (0,m) else (m,0)

private def OnAxis (z : G) (v : Bool) (m : F) : Prop := ∃ n, image z=axis v n m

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
  have E : image (star z) = ((image z).1,-(image z).2) := by simp [image,Zsqrtd.im_star]
  rw [E,hn]
  cases v <;> cases n <;> simp [axis]

private def magnitude (z : G) : F := ((normZ z:F))^2

private theorem fourth_table : ∀ x y : F, ∃ v n : Bool,
    (x^4-6*x^2*y^2+y^4,4*x*y*(x^2-y^2))=axis v n ((x^2+y^2)^2) := by decide +kernel

private theorem fourth_axis (z : G) : ∃ v, OnAxis (z^4) v (magnitude z) := by
  have E : image (z^4) =
      ((z.re:F)^4-6*(z.re:F)^2*(z.im:F)^2+(z.im:F)^4,
       4*(z.re:F)*(z.im:F)*((z.re:F)^2-(z.im:F)^2)) := by
    rw [show z^4=(z*z)*(z*z) by ring]
    rw [image_mul,image_mul z z]
    simp only [image]
    congr 1 <;> ring
  simpa [E,OnAxis,magnitude,normZ] using fourth_table z.re z.im

private theorem part_axis (z : G) (d : Digit) {v : Bool} (h : OnAxis (z^4) v (magnitude z)) :
    OnAxis ((part z d)^2) (if d=1 then false else v) (magnitude z) := by
  fin_cases d
  · simpa [part,←pow_mul,star_pow] using axis_star h
  · refine ⟨false,?_⟩
    change image ((z*star z)^2)=axis false false (magnitude z)
    rw [show (z*star z)^2=(z*star z)*(z*star z) by ring]
    rw [image_mul,image_mul z (star z)]
    simp only [image,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg,axis,magnitude,normZ,
      Int.cast_add,Int.cast_pow,Bool.false_eq_true,if_false]
    congr 1 <;> ring
  · simpa [part,←pow_mul] using h

private theorem zero_axis {z : G} {v : Bool} {m : F} (h : OnAxis z v m) (hm : m≠0) :
    (z.im:F)=0 ↔ v=false := by
  obtain ⟨s,S⟩ := h
  have E := congrArg Prod.snd S
  cases v <;> cases s <;> simp_all [image,axis]

private theorem parity : ∀ a b c d : Bool,
    (((a ^^ b) ^^ c) ^^ d)=false →
    ((a ^^ c) ^^ d)=false →
    ((b ^^ c) ^^ d)=false →
    a=false ∧ b=false ∧ c=d := by decide

/-- All four real columns force real fourth powers for the two balanced
row blocks. The two full row blocks lie on the same fourth-power axis. -/
theorem axes_of_blocks (B : Fin 4 → G) (unit : ∀ i, (normZ (B i):F)≠0)
    (real : ∀ j, (((∏ i : Fin 4, (part (B i) (pattern j i))^2 : G).im : ℤ):F)=0) :
    (((B 0)^4).im:F)=0 ∧ (((B 1)^4).im:F)=0 ∧
      ((((B 2)^4).im:F)=0 ↔ (((B 3)^4).im:F)=0) := by
  obtain ⟨a,A⟩ := fourth_axis (B 0)
  obtain ⟨b,C⟩ := fourth_axis (B 1)
  obtain ⟨c,D⟩ := fourth_axis (B 2)
  obtain ⟨d,E⟩ := fourth_axis (B 3)
  have nn (i : Fin 4) : magnitude (B i)≠0 := pow_ne_zero 2 (unit i)
  have N : ((magnitude (B 0)*magnitude (B 1))*magnitude (B 2))*magnitude (B 3)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (nn 0) (nn 1)) (nn 2)) (nn 3)
  have ax (j : Fin 4) := zero_axis (axis_mul (axis_mul (axis_mul
      (part_axis (B 0) (pattern j 0) A) (part_axis (B 1) (pattern j 1) C))
      (part_axis (B 2) (pattern j 2) D)) (part_axis (B 3) (pattern j 3) E)) N
  have H (j : Fin 4) := (ax j).mp (by simpa only [Fin.prod_univ_four] using real j)
  have H0 : (((a ^^ b) ^^ c) ^^ d)=false := H 0
  have H2 : ((a ^^ c) ^^ d)=false := by simpa [pattern] using H 2
  have H3 : ((b ^^ c) ^^ d)=false := by simpa [pattern] using H 3
  obtain ⟨a0,b0,cd⟩ := parity a b c d H0 H2 H3
  exact ⟨(zero_axis A (nn 0)).mpr a0,(zero_axis C (nn 1)).mpr b0,
    (zero_axis D (nn 2)).trans (cd ▸ (zero_axis E (nn 3)).symm)⟩

#print axioms axes_of_blocks
end MagicSquareCenter.MixedInertOffsets
