import MagicSquareResearch.EdgeMinimalFirstBitRatio
import MagicSquareResearch.EdgeBinaryQuarticResidualNorms

/-! Full rational divisibility and the height bound for a first-bit fibre. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual

theorem first_bit_blocks_eq_of_support {f m n : ℕ} (fp : 0 < f)
    (prod : f=m*n) (label : f.primeFactors → Bool × Bool) (bit : Bool)
    (hm : ∀ i : f.primeFactors, (i : ℕ) ∣ m → (label i).1 = bit)
    (hn : ∀ i : f.primeFactors, (i : ℕ) ∣ n → (label i).1 = !bit) :
    firstBitBlock label bit=m ∧ firstBitBlock label (!bit)=n := by
  let F := firstBitBlock label bit
  let K := firstBitBlock label (!bit)
  have fk : F*K=f := first_bit_block_product fp label bit
  have H (M : ℕ) (u v : Bool) (ne : u ≠ v)
      (support : ∀ i : f.primeFactors, (i : ℕ) ∣ M → (label i).1=u) :
      M.Coprime (firstBitBlock label v) := by
    apply Nat.coprime_of_dvd'
    intro p pp pm pv
    obtain ⟨i,rfl,ht⟩ := (prime_dvd_first_bit_block fp pp label v).mp pv
    exact (ne ((support i pm).symm.trans ht)).elim
  have ne : bit ≠ !bit := by cases bit <;> decide
  have cm : m.Coprime K := H m bit (!bit) ne hm
  have cn : n.Coprime F := H n (!bit) bit ne.symm hn
  have dmf : m∣f := prod ▸ dvd_mul_right m n
  have dnf : n∣f := prod ▸ dvd_mul_left n m
  have dFf : F∣f := fk ▸ dvd_mul_right F K
  have dKf : K∣f := fk ▸ dvd_mul_left K F
  exact ⟨Nat.dvd_antisymm (cn.symm.dvd_of_dvd_mul_right (prod ▸ dFf))
      (cm.dvd_of_dvd_mul_right (show m ∣ F*K by rw [fk]; exact dmf)),
    Nat.dvd_antisymm (cm.symm.dvd_of_dvd_mul_left (prod ▸ dKf))
      (cn.dvd_of_dvd_mul_left (show n ∣ F*K by rw [fk]; exact dnf))⟩

/-- If all primes of a first-bit fibre select the same linear factor,
its full rational square divides that nonzero factor. -/
theorem first_bit_factor_bound {f F k : ℕ} {a b : ℤ} (fp : 0 < f)
    (edge : a+b=24*(f:ℤ)^2) {w : Fin 4 → G} {g x y : G} {bit : Bool}
    (off : ∀ j, offset (w j)=directions a b j)
    (fk : f=F*k) (gn : normZ g=(F:ℤ)^2)
    (hx : w 0=g*x) (hy : orientedRoot bit (w 1)=g*y)
    (nx : normZ x=(5*(k:ℤ))^2) (ny : normZ y=(5*(k:ℤ))^2)
    (cg : IsCoprime g (star g)) (cx : IsCoprime (star g) x)
    (s : Bool)
    (localSign : ∀ p : ℕ, p.Prime → p∣F →
      ∃ E : G →+* ZMod p, (2 : ZMod p) ≠ 0 ∧ (normZ y : ZMod p) ≠ 0 ∧
        E x=(signInt s : ZMod p)*E gaussianI*E y) :
    ((F^2 : ℕ) : G) ∣ linearFactor s x y ∧ F^4 ≤ 100*k^2 := by
  have hW : orientedSquare true (w 0)+orientedSquare bit (w 1)=g^2*(x^2+y^2) := by
    rw [←oriented_root_sq,←oriented_root_sq,show orientedRoot true (w 0)=w 0 from rfl,
      hx,hy,mul_pow,mul_pow,mul_add]
  have imW : (g^2*(x^2+y^2)).im=24*(f:ℤ)^2 := by
    rw [←hW,Zsqrtd.im_add,oriented_square_im,oriented_square_im,off,off]
    exact edge
  have fdiv : (F:ℤ)^2 ∣ 24*(f:ℤ)^2 := by
    refine ⟨24*(k:ℤ)^2,?_⟩
    rw [show (f:ℤ)=(F:ℤ)*(k:ℤ) by exact_mod_cast fk]
    ring
  have content := equal_norm_sum_content (x:=x^2) (y:=y^2) cg (cx.pow_right (n:=2))
    (by rw [normZ_pow,normZ_pow,nx,ny])
    (by rw [imW,gn]; exact fdiv)
  rw [gn] at content
  have cast : ((F^2 : ℕ) : G) = (((F:ℤ)^2:ℤ) : G) := by push_cast; rfl
  have d : ((F^2 : ℕ) : G) ∣ linearFactor s x y := by
    apply rational_dvd_linear_factor s (nx.trans ny.symm) (cast ▸ content)
    exact fun p pp hp => localSign p pp (pp.dvd_of_dvd_pow hp)
  have ne : linearFactor s x y ≠ 0 := by
    intro z
    have H := linear_factor_product s x y
    rw [z,zero_mul] at H
    rw [← H,mul_zero] at imW
    have pos : 0 < 24*(f:ℤ)^2 := by positivity
    exact pos.ne' imW.symm
  have lower : (F:ℤ)^4 ≤ normZ (linearFactor s x y) := by
    apply Int.le_of_dvd (by rw [normZ_eq]; exact GaussianInt.norm_pos.mpr ne)
    obtain ⟨q,h⟩ := d
    have scalar : normZ ((F^2 : ℕ) : G)=(F:ℤ)^4 := by
      simp only [normZ,Zsqrtd.re_natCast,Zsqrtd.im_natCast,zero_pow (by decide : 2 ≠ 0),add_zero]
      push_cast
      ring
    exact ⟨normZ q,by rw [h,normZ_mul,scalar]⟩
  have upper : normZ (linearFactor s x y) ≤ 100*(k:ℤ)^2 := by
    have H := linear_norm_sum x y
    have A (z : G) : 0 ≤ normZ z := by rw [normZ_eq]; exact GaussianInt.norm_nonneg z
    rw [nx,ny] at H
    cases s
    · simp [linearFactor,signInt]
      linarith [A (x-gaussianI*y)]
    · simp [linearFactor,signInt]
      linarith [A (x+gaussianI*y)]
  exact ⟨d,by exact_mod_cast lower.trans upper⟩

#print axioms first_bit_blocks_eq_of_support
#print axioms first_bit_factor_bound

end MagicSquareCenter.EdgeBinaryQuartic
