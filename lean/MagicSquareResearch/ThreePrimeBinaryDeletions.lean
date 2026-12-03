import MagicSquareResearch.ThreePrimeBinaryComparison
import MagicSquareResearch.ThreePrimeBinaryNamed

/-! The two physical deletions for each of the ten distinct-exception one-full forms. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

def doubled (i j k : Fin 4) : Bool := decide (i.val<2 ∧ 2≤j.val ∧ 2≤k.val)
private def wt (b : Bool) : ℤ := if b then 2 else 1
private def cx (i : Fin 4) : ℤ := ![1,0,1,1] i
private def cy (i : Fin 4) : ℤ := ![0,1,1,-1] i

private theorem signs {w : Fin 4 → ℤ} (layout : Layout (w 0) (w 1) (w 2) (w 3))
    {i j k : Fin 4} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ a b c : Bool, (signI a * wt (doubled i j k))*w i +
      (signI b * wt (doubled j i k))*w j + (signI c * wt (doubled k i j))*w k=0 := by
  have roles : ∀ i j k : Fin 4, i≠j → i≠k → j≠k → ∃ a b c : Bool,
      ∀ C ∈ [cx,cy], (signI a*wt (doubled i j k))*C i + (signI b*wt (doubled j i k))*C j +
        (signI c*wt (doubled k i j))*C k=0 := by
    decide +kernel
  obtain ⟨a,b,c,h⟩ := roles i j k ij ik jk
  obtain ⟨x,y,h0,h1,h2,h3⟩ := layout
  have P (v : Fin 4) : PM (w v) (cx v*x+cy v*y) := by
    fin_cases v <;> simp [cx,cy,PM] at * <;> omega
  have orient (z : Fin 4) (s : Bool) : ∃ t : Bool, signI t*w z=signI s*(cx z*x+cy z*y) := by
    rcases P z with H|H
    · exact ⟨s,by rw [H]⟩
    · exact ⟨!s,by cases s <;> simp [H,signI]⟩
  obtain ⟨a',A⟩ := orient i a
  obtain ⟨b',B⟩ := orient j b
  obtain ⟨c',C⟩ := orient k c
  refine ⟨a',b',c',?_⟩
  have hx := h cx (by simp)
  have hy := h cy (by simp)
  linear_combination wt (doubled i j k)*A + wt (doubled j i k)*B + wt (doubled k i j)*C + x*hx + y*hy

private def rr (b : Bool) : Fin 3 := if b then 2 else 1

/-- The selected row has a pair of like extreme digits and one balanced digit.
The other row supplies either adjacent or opposite digits for the pair. -/
private def FrameOK (n : Fin 28) (row skew adjacent : Bool) (i j k : Fin 4) : Prop :=
  i≠j ∧ i≠k ∧ j≠k ∧ namedDigit n i 0=0 ∧ namedDigit n j 0=0 ∧ namedDigit n k 0=0 ∧
  namedDigit n i (rr row)≠1 ∧ namedDigit n j (rr row)=namedDigit n i (rr row) ∧
  namedDigit n k (rr row)=1 ∧ namedDigit n i (rr (!row))≠namedDigit n j (rr (!row)) ∧
  doubled i j k=skew ∧ doubled j i k=false ∧
  decide (namedDigit n i (rr (!row))=1 ∨ namedDigit n j (rr (!row))=1)=adjacent

private instance (n row skew adjacent i j k) : Decidable (FrameOK n row skew adjacent i j k) := by
  unfold FrameOK; infer_instance

private def deletion (n : Fin 28) (row skew adjacent : Bool) := ∃ i j k, FrameOK n row skew adjacent i j k
private instance (n row skew adjacent) : Decidable (deletion n row skew adjacent) := by
  unfold deletion; infer_instance

private theorem lower_bound {A : Fin 3 → G} (B : Blocks A) {n : Fin 28} {row skew adj : Bool}
    (lay : let w := namedWord n A; Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)))
    (d : deletion n row skew adj) :
    (if skew then normZ (A (rr row)) else normZ (A (rr row))^2) <
      (if adj then normZ (A (rr (!row))) else normZ (A (rr (!row)))^2) := by
  obtain ⟨i,j,k,IJ,IK,JK,i0,j0,k0,ei,ej,ek,neq,wi,wj,wa⟩ := d
  let l := rr row
  let m := rr (!row)
  let V := namedDigit n
  let t := side (decide (V i l=2)) (A l)
  have f (z) (d : Digit) (ne : d≠1) : part z d=(side (decide (d=2)) z)^2 := by
    fin_cases d <;> simp_all [part,side]
  have normt : normZ t=normZ (A l) := side_norm ..
  have tt : t*star t=A l*star (A l) := by
    rw [←Zsqrtd.norm_eq_mul_conj,←Zsqrtd.norm_eq_mul_conj,←normZ_eq,←normZ_eq,normt]
  have word (v : Fin 4) (F : V v 0=0) :
      namedWord n A v=(star (A 0))^2 * part (A l) (V v l) * part (A m) (V v m) := by
    change part (A 0) (V v 0)*part (A 1) (V v 1)*part (A 2) (V v 2)=_
    rw [F]
    change (star (A 0))^2*part (A 1) (V v 1)*part (A 2) (V v 2)=_
    cases row
    · rfl
    · change _ = (star (A 0))^2*part (A 2) (V v 2)*part (A 1) (V v 1)
      ac_rfl
  change V j l=V i l at ej
  change V i l≠1 at ei
  change V k l=1 at ek
  have I := word i i0
  rw [f _ _ ei] at I
  have J := word j j0
  rw [ej,f _ _ ei] at J
  have K := word k k0
  rw [ek] at K
  change namedWord n A k=(star (A 0))^2*(A l*star (A l))*part (A m) (V k m) at K
  rw [←tt] at K
  obtain ⟨x,y,z,H⟩ := signs (w:=fun j => offset (namedWord n A j)) lay IJ IK JK
  rw [wi,wj] at H
  simp only [wt,Bool.false_eq_true,if_false,mul_one] at H
  change (signI x*(if skew then 2 else 1))*offset (namedWord n A i) + signI y*offset (namedWord n A j)+
    (signI z*wt (doubled k i j))*offset (namedWord n A k)=0 at H
  rw [I,J,K] at H
  have distinct0 : l≠0 := by cases row <;> decide
  have distinctm : l≠m := by cases row <;> decide
  have P := side_primitive (B.primitive l) (decide (V i l=2))
  have C : IsCoprime (star t) t := (cop_conj P (by rw [normt]; exact B.odd l)).symm
  have C0 : IsCoprime (star t) (star (A 0)) := cop_gauss (by simpa only [normZ_star,normt] using B.cop l 0 distinct0)
  have CU : IsCoprime (star t) (A m) := cop_gauss (by simpa only [normZ_star,normt] using B.cop l m distinctm)
  have CV : IsCoprime (star t) (star (A m)) := cop_gauss (by simpa only [normZ_star,normt] using B.cop l m distinctm)
  have D := local_cancellation (b:=t) (C0.pow_right (n:=2)) C H
  have pg := EFEComposite.primitive_pow (side_primitive P false) (by change Odd (normZ (star t)); rw [normZ_star,normt]; exact B.odd l) 2
  have res := compare_digits (T:=normZ (A l)) (by have := B.big l; omega) (B.odd l) pg
    (by change normZ ((star t)^2)=_; rw [normZ_pow,normZ_star,normt]) (B.primitive m) (B.odd m) (B.big m)
    CU.pow_left CV.pow_left skew x y neq D
  have same : (if adj then normZ (A m) else normZ (A m)^2) =
      (if V i m=1 ∨ V j m=1 then normZ (A m) else normZ (A m)^2) := by
    change decide (V i m=1 ∨ V j m=1)=adj at wa
    rw [←wa]; by_cases h : V i m=1 ∨ V j m=1 <;> simp [h]
  change _ < (if adj then normZ (A m) else normZ (A m)^2)
  rw [same]; exact res

/-- Every last-section comparison is used with the actual physical deletion. -/
theorem ten_excluded (n : Fin 28) (member : 18≤n.val) {A : Fin 3 → G} (B : Blocks A)
    (lay : let w := namedWord n A; Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) : False := by
  have table : ∀ n : Fin 28, 18≤n.val →
      (deletion n false false true ∧ deletion n true true false) ∨
      (∃ s a t b : Bool, (s=false ∨ a=true) ∧ (t=false ∨ b=true) ∧ deletion n false s a ∧ deletion n true t b) := by
    decide +kernel
  have direct (t s : ℤ) (tp : 1<t) (sp : 1<s) (u v : Bool) (good : u=false ∨ v=true)
      (H : (if u then t else t^2)<(if v then s else s^2)) : t<s := by
    cases u <;> cases v <;> simp_all
    all_goals first | exact lt_of_pow_lt_pow_left₀ 2 (by omega) H | nlinarith
  rcases table n member with ⟨d,f⟩|⟨s,a,t,b,hq,hr,d,f⟩
  · have H := lower_bound B lay d
    have K := lower_bound B lay f
    simp [rr] at H K
    omega
  · have H := direct _ _ (B.big _) (B.big _) s a hq (lower_bound B lay d)
    have K := direct _ _ (B.big _) (B.big _) t b hr (lower_bound B lay f)
    simp [rr] at H K
    omega

#print axioms ten_excluded
end ThreePrimeResidual.Physical.Binary
