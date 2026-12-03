import MagicSquareResearch.TwoPrimeCenterCorner
import MagicSquareResearch.ThreePrimeLayoutContent

/-! Integer edge quotients and their product bound from the signed words. -/
namespace TwoPrimeCenter.Intermediate

open ThreePrimeResidual ThreePrimeResidual.Physical

private theorem real_cap {z : G} {L : ℤ} (pos : 0≤L) (h : normZ z=L^2) :
    |z.re| ≤ L := by
  by_contra! hle
  have H := mul_pos (sub_pos.mpr hle) (show 0 < |z.re|+L by omega)
  change z.re^2+z.im^2=L^2 at h
  nlinarith only [H,h,sq_abs z.re,sq_nonneg z.im]

private theorem cast_real {Z : G} (h : Z.im=0) : (Z.re:G)=Z := by
  ext <;> simp [h]

theorem signed_star_norm {ε : ℤ} (h : ε^2=1) (z : G) :
    normZ ((ε:G)*star z)=normZ z := by
  rw [normZ_mul,normZ_star]
  have E : normZ (ε:G)=ε^2 := by simp [normZ,Zsqrtd.re_intCast,Zsqrtd.im_intCast]
  rw [E,h,one_mul]

/-- At the omitted edge the three signed terms have equal norm. Factoring
their real sum gives an integer multiple of the conjugate extreme square. -/
theorem edge_quotient {A C X Y : G} {P Q : ℤ} (hp : 0<P) (hq : 0<Q)
    (prim : EFEComposite.Primitive A) (aNorm : normZ A=P^4)
    (cNorm : normZ C=Q^4) (xNorm : normZ X=Q^4) (yNorm : normZ Y=Q^4)
    (real : (A*(C-X-Y)).im=0) :
    ∃ m : ℤ, C=X+Y+(m:G)*star A ∧ |m| * P^2≤3*Q^2 := by
  let H := C-X-Y
  have R : ((A*H).re:G)=A*H := cast_real real
  have D : A∣((A*H).re:G) := by rw [R]; exact dvd_mul_right _ _
  obtain ⟨m,M⟩ := primitive_norm_dvd_integer prim D
  have nz : A≠0 := by
    intro h
    have H' : normZ A=0 := by rw [h]; decide
    rw [aNorm] at H'
    exact (pow_ne_zero _ hp.ne') H'
  have Eq : H=(m:G)*star A := by
    apply mul_left_cancel₀ nz
    rw [←R,M,Int.cast_mul,←norm_product]
    ring
  have T : C=X+Y+(m:G)*star A := by dsimp [H] at Eq; linear_combination Eq
  have rc : (A*H).re=(A*C).re-(A*X).re-(A*Y).re := by
    dsimp only [H]
    rw [mul_sub,mul_sub,Zsqrtd.re_sub,Zsqrtd.re_sub]
  have cap (z : G) (hz : normZ z=Q^4) : |(A*z).re|≤P^2*Q^2 := by
    apply real_cap (by positivity)
    rw [normZ_mul,aNorm,hz]
    ring
  have c := abs_le.mp (cap C cNorm)
  have x := abs_le.mp (cap X xNorm)
  have y := abs_le.mp (cap Y yNorm)
  have bound : |(A*H).re|≤3*(P^2*Q^2) := by
    rw [rc]
    exact abs_le.mpr ⟨by omega,by omega⟩
  rw [M,abs_mul,aNorm,abs_of_nonneg (by positivity : 0≤P^4)] at bound
  refine ⟨m,T,?_⟩
  apply le_of_mul_le_mul_left (a:=P^2) _ (by positivity)
  nlinarith only [bound]

theorem edge_product_bound {P Q δ ν : ℤ} (p : 0<P) (q : 0<Q)
    (u : |δ| * P^2≤3*Q^2) (v : |ν| * Q^2≤3*P^2) : |δ*ν|≤9 := by
  have H := mul_le_mul u v (by positivity) (by positivity)
  rw [abs_mul]
  apply le_of_mul_le_mul_left (a:=P^2*Q^2) _ (by positivity)
  nlinarith only [H]

#print axioms edge_quotient
end TwoPrimeCenter.Intermediate
