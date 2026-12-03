import MagicSquareResearch.MixedFullRowCyclotomic
import MagicSquareResearch.EFERungeCompositeComponent

/-! Local leading terms of the two unreduced edge equations. -/
namespace MagicSquareCenter.MixedFullRow
open ThreePrimeResidual

structure MixedWords where
  U : G
  V : G
  X : G
  Y : G
  sumEdge : V.im=U.im+X.im
  diffEdge : Y.im=U.im-X.im
  pos : Y*V^2=star X*(star U)^2
  reciprocal : star Y*(star U)^2=X*V^2

private theorem delta_eq {R : Type*} [CommRing R] (f : G →+* R) (z : G) :
    f z-f (star z)=f (⟨0,2⟩:G)*(z.im:ℤ) := by
  have E : z-star z=(⟨0,2⟩:G)*(z.im:G) := by ext <;> simp <;> try ring
  simpa only [map_sub,map_mul,map_intCast] using congrArg f E

/-- h is V/conj(U) on the component killing U, so it is the product of the
two normalized heavy phases. Switching split components inverts h. -/
theorem local_cubic {R : Type*} [CommRing R] (f : G →+* R) (W : MixedWords)
    (uk : f W.U=0) (vk : f (star W.V)=0) (uu : IsUnit (f (star W.U))) (vu : IsUnit (f W.V))
    (same : Bool) (xk : (if same then f W.X else f (star W.X))=0)
    (yk : (if same then f (star W.Y) else f W.Y)=0) :
    ∃ h : R, IsUnit h ∧ f W.V=h*f (star W.U) ∧ (if same then cyc h else other h)=0 := by
  obtain ⟨b,be⟩ := uu
  let h := f W.V*↑(b⁻¹)
  have Hv : f W.V=h*f (star W.U) := by rw [←be]; simp [h,mul_assoc]
  have hu : IsUnit h := vu.mul (b⁻¹).isUnit
  have sum : f W.V-f (star W.V)=(f W.U-f (star W.U))+(f W.X-f (star W.X)) := by
    simp only [delta_eq,W.sumEdge,Int.cast_add,mul_add]
  have diff : f W.Y-f (star W.Y)=(f W.U-f (star W.U))-(f W.X-f (star W.X)) := by
    simp only [delta_eq,W.diffEdge,Int.cast_sub,mul_sub]
  rw [uk,vk,Hv] at sum
  rw [uk] at diff
  refine ⟨h,hu,Hv,?_⟩
  have bu : IsUnit (f (star W.U)) := be ▸ b.isUnit
  cases same with
  | true =>
    change f W.X=0 at xk
    change f (star W.Y)=0 at yk
    change cyc h=0
    rw [xk] at sum
    rw [xk,yk] at diff
    have H := congrArg f W.pos
    simp only [map_mul,map_pow,Hv,mul_pow] at H
    have D : f W.Y*h^2=f (star W.X) := (bu.pow 2).mul_left_inj.mp (by simpa only [mul_assoc] using H)
    apply bu.mul_left_inj.mp
    unfold cyc
    linear_combination -D+h^2*diff+(h^2-1)*sum
  | false =>
    change f (star W.X)=0 at xk
    change f W.Y=0 at yk
    change other h=0
    rw [xk] at sum
    rw [xk,yk] at diff
    have H := congrArg f W.reciprocal
    simp only [map_mul,map_pow,Hv,mul_pow] at H
    have D : f (star W.Y)=f W.X*h^2 := (bu.pow 2).mul_left_inj.mp (by simpa only [mul_assoc] using H)
    apply bu.mul_left_inj.mp
    unfold other
    linear_combination -D-diff+(h^2-1)*sum

/-- An integral trace ratio for the two unreduced heavy columns. -/
theorem trace_identity {U V : G} {n d : ℤ} (N : normZ V=normZ U) (nz : normZ U≠0)
    (rat : n*normZ U=d*(U*V).re) :
    2*(n:G)*V*star U=(d:G)*(V^2+(star U)^2) := by
  have scale (z : G) : (normZ z:G)=z*star z := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have H := congrArg (fun t : ℤ => (t:G)) rat
  push_cast at H
  have trace (z : G) : 2*(z.re:G)=z+star z := by ext <;> simp <;> try ring
  have twoH : 2*(n:G)*(normZ U:G)=(d:G)*(U*V+star V*star U) := by
    rw [←star_mul,←trace]
    linear_combination 2*H
  have Gnz : (normZ U:G)≠0 := by exact_mod_cast nz
  apply mul_right_cancel₀ Gnz
  calc 2*(n:G)*V*star U*(normZ U:G)=(2*(n:G)*(normZ U:G))*V*star U := by ring
       _ = (d:G)*((U*star U)*V^2+(V*star V)*(star U)^2) := by rw [twoH]; ring
       _ = _ := by rw [←scale,←scale,N]; ring

/-- The selected cubic forces its own rational factor in the *same* ring;
the ring may be Z/p⁴. -/
theorem local_trace {R : Type*} [CommRing R] (f : G →+* R) (W : MixedWords)
    {h : R} (unit : IsUnit h) (base : IsUnit (f (star W.U))) (H : f W.V=h*f (star W.U))
    {n d : ℤ} (tr : 2*(n:G)*W.V*star W.U=(d:G)*(W.V^2+(star W.U)^2))
    (same : Bool) (C : (if same then cyc h else other h)=0) :
    (if same then K (n:R) d else L (n:R) d)=0 := by
  have E := congrArg f tr
  simp only [map_mul,map_pow,map_add,map_intCast,map_ofNat,H] at E
  have T : 2*(n:R)*h=(d:R)*(h^2+1) := by
    apply (base.pow 2).mul_left_inj.mp
    linear_combination E
  obtain ⟨A,B⟩ := trace_factors T
  cases same
  · change other h=0 at C
    rw [C,mul_zero,zero_mul] at B
    exact (unit.pow 3).mul_right_inj.mp (by simpa using B)
  · change cyc h=0 at C
    rw [C,mul_zero,zero_mul] at A
    exact (unit.pow 3).mul_right_inj.mp (by simpa using A)

#print axioms local_cubic
#print axioms local_trace
end MagicSquareCenter.MixedFullRow
