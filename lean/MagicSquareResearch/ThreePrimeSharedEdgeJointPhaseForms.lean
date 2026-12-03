import MagicSquareResearch.ThreePrimeSharedEdgeJointPhaseOrbits
import MagicSquareResearch.EFEProjectiveCore

/-! The factored tests in the two norm-one phases. -/
namespace ThreePrimeResidual.SharedEdge.JointPhase

abbrev QI := EFEProjective.Quad ℚ
open EFEProjective (scalar)

def val (b : Bool) : ℚ := if b then 1 else -1

def side (Z : QI) (b : Bool) : QI := if b then Z else star Z

def blocks (z w : QI) (o : Orientation) (i : Fin 3) : QI :=
  (side z (o.1 i)*side w (o.2.1 i))^2

def test (B : Fin 3 → QI) (e : Fin 3 → ℚ) (Y : ℚ) : ℚ :=
  let lr := e 0*(B 0).re+e 1*(B 1).re-e 2*(B 2).re
  let li := e 0*(B 0).im+e 1*(B 1).im-e 2*(B 2).im
  let mr := e 0*(B 0).re-e 1*(B 1).re
  let mi := e 0*(B 0).im-e 1*(B 1).im
  (mi*lr-mr*li)^2-(lr^2+li^2)*Y^2

def evaluate (z w : QI) (o : Orientation) (Y : ℚ) : ℚ :=
  test (blocks z w o) (fun i => val (o.2.2 i)) Y

def rephased (g : Move) (z w : QI) : QI × QI :=
  if g.1 then (side w (!g.2.2.1),side z (!g.2.1))
  else (side z (!g.2.1),side w (!g.2.2.1))

theorem side_flip (z : QI) (g b : Bool) : side z (flip g b)=side (side z (!g)) b := by
  cases g <;> cases b <;> simp [side,flip]

private theorem val_flip (g b : Bool) : val (flip g b)=val (!g)*val b := by
  cases g <;> cases b <;> norm_num [val,flip]

private theorem cornerSwap_values :
    cornerSwap 0=1 ∧ cornerSwap 1=0 ∧ cornerSwap 2=2 := by decide

private theorem scale_signs (B : Fin 3 → QI) (e : Fin 3 → ℚ) (Y : ℚ) (g : Bool) :
    test B (fun i => val (!g)*e i) Y=test B e Y := by
  cases g <;> norm_num [test,val]
  ring

private theorem swap_corners (B : Fin 3 → QI) (e : Fin 3 → ℚ) (Y : ℚ) :
    test (fun i => B (cornerSwap i)) (fun i => e (cornerSwap i)) Y=test B e Y := by
  obtain ⟨a,b,c⟩ := cornerSwap_values
  simp only [test,a,b,c]
  ring

theorem blocks_move (g : Move) (o : Orientation) (z w : QI) (i : Fin 3) :
    blocks z w (move g o) i=blocks (rephased g z w).1 (rephased g z w).2 o
      (if g.2.2.2.1 then cornerSwap i else i) := by
  rcases g with ⟨r,p,q,c,s⟩
  cases r <;> simp [blocks,move,side_flip,rephased,mul_comm]

theorem evaluate_move (g : Move) (o : Orientation) (z w : QI) (Y : ℚ) :
    evaluate z w (move g o) Y=evaluate (rephased g z w).1 (rephased g z w).2 o Y := by
  rcases g with ⟨r,p,q,c,s⟩
  unfold evaluate
  rw [funext (blocks_move (r,p,q,c,s) o z w)]
  change test _ (fun i => val (flip s (o.2.2 (if c then cornerSwap i else i)))) Y=_
  simp only [val_flip,scale_signs]
  cases c
  · rfl
  · simpa only [if_true,if_pos (show true=true from rfl)] using
      swap_corners (blocks (rephased (r,p,q,true,s) z w).1 (rephased (r,p,q,true,s) z w).2 o)
        (fun i => val (o.2.2 i)) Y

/-- After putting the pivot at a corner or the edge the two nonpivot
phases are conjugate. These are their two half phases. -/
def pivotPhase (z w : QI) : QI := z*w

def legPhase (z w : QI) : QI := star z*w

theorem canonical_blocks (z w : QI) (k : Fin 7) :
    blocks z w (canonical k)=
      if pivotEdge k then ![(legPhase z w)^2,(star (legPhase z w))^2,(pivotPhase z w)^2]
      else ![(pivotPhase z w)^2,(legPhase z w)^2,(star (legPhase z w))^2] := by
  funext i
  cases h : pivotEdge k <;> fin_cases i <;>
    simp [blocks,canonical,h,pivotPhase,legPhase,side,star_mul,mul_comm]

/-- At the corner pivot, the determinant and the length appear as two
factored terms. The two corrected corner signs are independent here. -/
theorem corner_factor {A B : QI} (s t : ℚ) (Y : ℚ)
    (hs : s^2=1) (ht : t^2=1) :
    test ![A,B,star B] ![s,t,1] Y =
    (s*(2*t-1)*A.im*B.re-s*(2*t+1)*A.re*B.im+2*t*B.re*B.im)^2 -
      ((s*A.re+(t-1)*B.re)^2+(s*A.im+(t+1)*B.im)^2)*Y^2 := by
  have a : s=1 ∨ s= -1 := by
    have H : (s-1)*(s+1)=0 := by linear_combination hs
    rcases mul_eq_zero.mp H with H|H
    · left; linarith
    · right; linarith
  have b : t=1 ∨ t= -1 := by
    have H : (t-1)*(t+1)=0 := by linear_combination ht
    rcases mul_eq_zero.mp H with H|H
    · left; linarith
    · right; linarith
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [test] <;> ring

theorem edge_same_factor {A B : QI} (s Y : ℚ) (hs : s^2=1) :
    test ![B,star B,A] ![s,s,1] Y =
      (4*B.im^2-Y^2)*(2*s*B.re-A.re)^2-Y^2*A.im^2 := by
  have H : (s-1)*(s+1)=0 := by linear_combination hs
  rcases mul_eq_zero.mp H with H|H
  · have h : s=1 := by linarith
    simp [h,test]
    ring
  · have h : s= -1 := by linarith
    simp [h,test]
    ring

theorem edge_opposite_factor {A B : QI} (Y : ℚ) :
    test ![B,star B,A] ![1,-1,1] Y =
      (4*B.re^2-Y^2)*(2*B.im-A.im)^2-Y^2*A.re^2 := by
  simp [test]
  ring

theorem edge_matched_same_factor (A V : QI) (s : ℚ) (hs : s^2=1) :
    test ![V^2,star (V^2),A] ![s,s,1] V.im =
      V.im^2*((16*V.re^2-1)*(2*s*(V^2).re-A.re)^2-A.im^2) := by
  rw [edge_same_factor s V.im hs]
  simp only [pow_two,QuadraticAlgebra.im_mul]
  ring

/-- With opposite signs and the matched shared word, the discriminant
lies on a double cover of the rational line. -/
theorem opposite_matched_quartic {a b c d v : ℚ}
    (unitA : a^2+b^2=1) (unitB : c^2+d^2=1)
    (Y : v^2=(1-c)/2) (vn : v≠0)
    (H : (4*c^2-v^2)*(2*d-b)^2-v^2*a^2=0) :
    ∃ h : ℚ, h^2=2*(8*c^4+c^3-7*c^2-c+1) := by
  let K := 8*c^2+c-1
  have E : (2*d-b)^2*K=(1-c)*(1-b^2) := by
    rw [Y,show a^2=1-b^2 by linarith] at H
    dsimp [K]
    linear_combination 2*H
  have J : (4*c^2*b-d*K)^2=(1-c)*(8*c^4+c^3-7*c^2-c+1) := by
    dsimp [K] at E ⊢
    linear_combination 2*c^2*E + (c-1)*(8*c^2+c-1)*unitB
  refine ⟨(4*c^2*b-d*K)/v,?_⟩
  rw [div_pow,J,Y]
  have v1 : 1-c≠0 := by
    intro Z
    rw [Z,zero_div] at Y
    exact (pow_ne_zero _ vn) Y
  field_simp [v1]

/-- With opposite signs and the mismatched shared word, this quartic
equation retains the two unit-circle conditions. -/
theorem opposite_mismatched_form {a b c d y : ℚ}
    (unitB : c^2+d^2=1) (Y : y^2=(1-a)/2)
    (H : (4*c^2-y^2)*(2*d-b)^2-y^2*a^2=0) :
    (2*d-b)^2*(7+a-8*d^2)=(1-a)*a^2 := by
  rw [Y,show c^2=1-d^2 by linarith] at H
  linear_combination 2*H

/-- In either same-sign orbit with mismatched shared word, completing the
square factors off the double root at T = 1/2. -/
theorem same_mismatched_cubic {a b c d y s : ℚ}
    (A : a^2+b^2=1) (B : c^2+d^2=1) (Y : y^2=(1-a)/2) (yn : y≠0)
    (S : s^2=1) (H : (4*d^2-y^2)*(2*s*c-a)^2-y^2*b^2=0) :
    ∃ h : ℚ, h^2= -64*(s*c)^3-28*(s*c)^2+60*(s*c)+33 := by
  let t := s*c
  have T : t^2=c^2 := by rw [show t=s*c from rfl,mul_pow,S,one_mul]
  have E : (2*t-a)^2*(7+a-8*t^2)=(1+a)*(1-a)^2 := by
    rw [Y,show b^2=(1+a)*(1-a) by linear_combination A,
      show d^2=1-t^2 by linarith only [B,T]] at H
    have H' : (4*(1-t^2)-(1-a)/2)*(2*t-a)^2-(1-a)/2*((1+a)*(1-a))=0 := by
      simpa only [t,mul_assoc] using H
    linear_combination 2*H'
  let u := 8-8*t^2-4*t
  let v := 32*t^3+4*t^2-28*t+1
  have J : (2*u*a+v)^2=(2*t-1)^2*(-64*t^3-28*t^2+60*t+33) := by
    dsimp [u,v]
    linear_combination (4*(8-8*t^2-4*t))*E
  have nt : 2*t-1≠0 := by
    intro h
    have t' : t=1/2 := by linarith
    rw [t'] at E
    have aa : (a-1)^2=0 := by linear_combination (1/4:ℚ)*E
    have a1 : a=1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by simpa only [pow_two] using aa)).elim id id)
    rw [a1] at Y
    norm_num at Y
    exact yn Y
  refine ⟨(2*u*a+v)/(2*t-1),?_⟩
  rw [div_pow,J,mul_comm ((2*t-1)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ nt)]

#print axioms evaluate_move
#print axioms canonical_blocks
#print axioms corner_factor
#print axioms edge_same_factor
#print axioms edge_opposite_factor
#print axioms edge_matched_same_factor
#print axioms opposite_matched_quartic
#print axioms opposite_mismatched_form
#print axioms same_mismatched_cubic
end ThreePrimeResidual.SharedEdge.JointPhase

