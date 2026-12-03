import MagicSquareResearch.TripleLightSixAllHalf

/-! Skew residue restrictions and exact recovery when the heavy direction is an edge. -/
namespace MagicSquareCenter.TripleLightSixAllHalf

open ThreePrimeResidual EFEExceptional
open ThreePrimeResidual.SharedEdge (Skew SkewPrime skew_prime)
open ThreePrimeResidual.SharedEdge.Balanced (Sign weight)
open ThreePrimeResidual.SharedCornerBalanced (Fits)

theorem skew_weights {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (p4 : p % 4 = 1) (q4 : q % 4 = 1)
    {P Q R : G} (NP : normZ P = p) (NQ : normZ Q = q) (NR : normZ R = r)
    {a b : ℤ} {heavy j k : Fin 4} (jh : j ≠ heavy) (kh : k ≠ heavy)
    (wj : weight heavy j = 1) (wk : weight heavy k = 2)
    (F : Fits (lightWord P Q R) a b j) (G' : Fits (lightWord Q P R) a b k)
    (H : Fits (heavyWord P Q R) a b heavy) : SkewPrime p ∧ SkewPrime q := by
  obtain ⟨s,S,C,D,A,B⟩ :=
    paired_projections hp hq pq (by omega) (by omega) NP NQ jh kh F G' H
  rw [wj,wk] at A B
  have C' : Skew C.f R := Or.inr (by
    rcases S with T|T
    · exact Or.inr (by rw [T] at A; push_cast at A; linear_combination A)
    · exact Or.inl (by rw [T] at A; push_cast at A; linear_combination -A))
  have D' : Skew D.f R := Or.inl (by
    rcases S with T|T
    · exact Or.inr (by rw [T] at B; push_cast at B; linear_combination B)
    · exact Or.inl (by rw [T] at B; push_cast at B; linear_combination B))
  exact ⟨skew_prime hp hr pr p4 NR C.f C',skew_prime hq hr qr q4 NR D.f D'⟩

private theorem eq_signed {x y : ℤ} (h : |x|=|y|) : ∃ s : ℤ, Sign s ∧ y=s*x := by
  rcases abs_eq_abs.mp h with e|e
  · exact ⟨1,Or.inl rfl,by simpa using e.symm⟩
  · exact ⟨-1,Or.inr rfl,by omega⟩

private theorem abs_signed {s x : ℤ} (hs : Sign s) : |s*x|=|x| := by
  rcases hs with e|e <;> simp [e]

def otherEdge (h : Fin 4) : Fin 4 := if h=2 then 3 else 2

def edgeKernel (P Q : G) (s t u : ℤ) : G :=
  (s:G)*(star P*Q)^8+(t:G)*(P*star Q)^8+(u:G)*(star P*star Q)^8

private theorem kernel_line (P Q R : G) (s t u : ℤ) :
    (edgeKernel P Q s t u * R^8).im =
      s*offset (lightWord P Q R)+t*offset (lightWord Q P R)-u*offset (lightWord R P Q) := by
  have C : ((star P*star Q)^8 * R^8).im = -offset (lightWord R P Q) := by
    have E : (star P*star Q)^8 * R^8 = star ((lightWord R P Q)^2) := by
      simp only [lightWord,star_pow,star_mul,star_star,←pow_mul,Nat.reduceMul,mul_pow]
      ring
    rw [E,Zsqrtd.im_star]
    rfl
  have A : (star P*Q)^8 * R^8 = (lightWord P Q R)^2 := by
    simp [lightWord,←pow_mul,mul_pow]
  have B : (P*star Q)^8 * R^8 = (lightWord Q P R)^2 := by
    simp [lightWord,←pow_mul,mul_pow,mul_comm]
  have scalar (a : ℤ) (w : G) : (((a:G)*w).im)=a*w.im := by simp [Zsqrtd.im_mul]
  unfold edgeKernel
  simp only [add_mul,mul_assoc,Zsqrtd.im_add,scalar,A,B,C,offset]
  ring

private theorem odd_real_pow {z : G} (h : Odd (normZ z)) : Odd (z^8).re := by
  have aux (w : G) : Odd (normZ w) → Odd (w^2).re := by
    rintro ⟨k,K⟩
    refine ⟨k-w.im^2,?_⟩
    simp [pow_two,Zsqrtd.re_mul,normZ] at K ⊢
    linarith
  have H := aux (z^4) (by rw [normZ_pow]; exact h.pow)
  simpa only [←pow_mul,Nat.reduceMul] using H

private theorem kernel_nonzero {P Q : G} (po : Odd (normZ P)) (qo : Odd (normZ Q))
    {s t u : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) : edgeKernel P Q s t u ≠ 0 := by
  have oddSign {x : ℤ} (h : Sign x) : Odd x := by rcases h with e|e <;> simp [e,odd_neg]
  have a : Odd ((star P*Q)^8).re := odd_real_pow (by rw [normZ_mul,normZ_star]; exact po.mul qo)
  have b : Odd ((P*star Q)^8).re := odd_real_pow (by rw [normZ_mul,normZ_star]; exact po.mul qo)
  have c : Odd ((star P*star Q)^8).re :=
    odd_real_pow (by rw [normZ_mul,normZ_star,normZ_star]; exact po.mul qo)
  have D : Odd (edgeKernel P Q s t u).re := by
    simp only [edgeKernel,Zsqrtd.re_add,Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
      zero_mul,mul_zero,add_zero]
    exact (((oddSign S).mul a).add_odd ((oddSign T).mul b)).add_odd ((oddSign U).mul c)
  intro z
  simp [z] at D

private theorem factor_axis {B C : G} (nz : C.re ≠ 0)
    (cop : EFEComposite.Primitive C) (axis : (B*C).im=0) :
    ∃ k : ℤ, B=(k:G)*star C := by
  rw [Zsqrtd.im_mul] at axis
  have E : C.re ∣ C.im*B.re := ⟨-B.im,by linear_combination axis⟩
  have cop' : Int.gcd C.re C.im=1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_nat_coprime.mpr cop)
  obtain ⟨k,K⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one E cop'
  have I : B.im=k*(-C.im) := by
    apply mul_left_cancel₀ nz
    rw [K] at axis
    linear_combination axis
  exact ⟨k,by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul,K,I,mul_comm]⟩

private theorem factor_axis_back {B C : G} {k : ℤ} (H : B=(k:G)*star C) :
    (B*C).im=0 := by
  rw [H,mul_assoc,mul_comm (star C) C,←Zsqrtd.norm_eq_mul_conj]
  rw [←Int.cast_mul]
  simp

/-- At either heavy edge, the fit of all four actual words is equivalent
to one primitive direction for the third eighth power and the second
signed projection. The same light signs occur in both equations. -/
theorem edge_reconstruction {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {P Q R : G} (NR : normZ R = r) (po : Odd (normZ P)) (qo : Odd (normZ Q))
    {heavy : Fin 4} (edge : 2 ≤ heavy.val) :
    (∃ a b : ℤ, Fits (lightWord P Q R) a b 0 ∧ Fits (lightWord Q P R) a b 1 ∧
      Fits (lightWord R P Q) a b (otherEdge heavy) ∧ Fits (heavyWord P Q R) a b heavy) ↔
    ∃ (s t u v k : ℤ), Sign s ∧ Sign t ∧ Sign u ∧ Sign v ∧ k≠0 ∧
      edgeKernel P Q s t u=(k:G)*star (R^8) ∧
      v*offset (heavyWord P Q R)=s*offset (lightWord P Q R)-t*offset (lightWord Q P R) := by
  let X := offset (lightWord P Q R)
  let Y := offset (lightWord Q P R)
  let Z := offset (lightWord R P Q)
  let W := offset (heavyWord P Q R)
  let w : ℤ := if heavy=2 then -1 else 1
  have wSign : Sign w := by unfold w; split <;> simp [Sign]
  have wd : w*w=1 := by rcases wSign with h|h <;> norm_num [h]
  have e0 (x y : ℤ) : directions x y (otherEdge heavy)=x+w*y := by
    fin_cases heavy
    · norm_num at edge
    · norm_num at edge
    · simp [directions,otherEdge,w,sub_eq_add_neg]
    · simp [directions,otherEdge,w]
  have e1 (x y : ℤ) : directions x y heavy=x-w*y := by
    fin_cases heavy
    · norm_num at edge
    · norm_num at edge
    · simp [directions,w]
    · simp [directions,w]
  change (∃ a b : ℤ, |X|=|a| ∧ |Y|=|b| ∧
    |Z|=|directions a b (otherEdge heavy)| ∧ |W|=|directions a b heavy|) ↔
    ∃ (s t u v k : ℤ), Sign s ∧ Sign t ∧ Sign u ∧ Sign v ∧ k≠0 ∧
      edgeKernel P Q s t u=(k:G)*star (R^8) ∧ v*W=s*X-t*Y
  constructor
  · rintro ⟨a,b,FX,FY,FZ,FW⟩
    obtain ⟨s,S,A⟩ := eq_signed FX
    obtain ⟨t,T,B⟩ := eq_signed FY
    obtain ⟨u,U,C⟩ := eq_signed FZ
    obtain ⟨v,V,D⟩ := eq_signed FW
    rw [e0,A,B] at C
    rw [e1,A,B] at D
    let t' := w*t
    have T' : Sign t' := ThreePrimeResidual.SharedEdge.Balanced.sign_mul wSign T
    have axis : (edgeKernel P Q s t' u * R^8).im=0 := by
      rw [kernel_line]
      change s*X+t'*Y-u*Z=0
      unfold t'
      linear_combination C
    have off := EFEComposite.pow_off_axes
      (by simpa using FullPrime.primitive_gaussian_power hr ro NR 1)
      (by rw [NR]; exact_mod_cast Nat.odd_iff.mpr ro)
      (by rw [NR]; exact_mod_cast hr.one_lt) (by decide : 0<8)
    obtain ⟨k,K⟩ := factor_axis off.1 (FullPrime.primitive_gaussian_power hr ro NR 8) axis
    have kn : k≠0 := by
      intro hk
      apply kernel_nonzero po qo S T' U
      simp [K,hk]
    exact ⟨s,t',u,v,k,S,T',U,V,kn,K,by unfold t'; linear_combination -D⟩
  · rintro ⟨s,t,u,v,k,S,T,U,V,_,K,D⟩
    have E := factor_axis_back K
    rw [kernel_line] at E
    change s*X+t*Y-u*Z=0 at E
    refine ⟨s*X,w*(t*Y),(abs_signed S).symm,?_,?_,?_⟩
    · rw [abs_signed wSign,abs_signed T]
    · rw [e0,←mul_assoc,wd,one_mul,show s*X+t*Y=u*Z by linarith,abs_signed U]
    · rw [e1,←mul_assoc,wd,one_mul,←D,abs_signed V]

/-- The coordinates of the third power have content one. Thus the
primitive direction is exactly the conjugate of the kernel divided
by its integer content, up to a common sign. -/
theorem reconstruction_content {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {R B : G} (NR : normZ R = r) {k : ℤ} (H : B=(k:G)*star (R^8)) :
    Int.gcd B.re B.im = k.natAbs := by
  have cop := FullPrime.primitive_gaussian_power hr ro NR 8
  rw [H]
  simp only [Int.gcd,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
    Zsqrtd.re_star,Zsqrtd.im_star,mul_zero,zero_mul,add_zero,zero_add,
    Int.natAbs_mul,Int.natAbs_neg,Nat.gcd_mul_left,cop,mul_one]

#print axioms reconstruction_content
#print axioms skew_weights
#print axioms edge_reconstruction

end MagicSquareCenter.TripleLightSixAllHalf

