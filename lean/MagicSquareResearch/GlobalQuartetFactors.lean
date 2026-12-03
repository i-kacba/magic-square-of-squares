import MagicSquareResearch.GlobalQuartetBlocks
import MagicSquareResearch.WitnessGaussian
import Mathlib.NumberTheory.SumTwoSquares

/-! A primitive opposite pair selects one entire conjugate factor above
each prime of its center. The only unit left in its phase is a real sign. -/

namespace GlobalQuartet

open MagicSquares.Witness

/-- The Gaussian half-sum of the two integer roots. -/
theorem square_pair_integer {e u v : ℕ} {d : ℤ}
    (hu : (u:ℤ)^2=(e:ℤ)^2+d) (hv : (v:ℤ)^2=(e:ℤ)^2-d) :
    ∃ w : GaussianInt, w.norm.natAbs=e^2 ∧ (w*w).im=d := by
  have parity (n : ℤ) : n^2%2=n%2 := by
    rw [pow_two,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one n with h|h <;> simp [h]
  have same : (u:ℤ)%2=(v:ℤ)%2 := by
    have := parity (u:ℤ)
    have := parity (v:ℤ)
    omega
  let x := ((u:ℤ)+(v:ℤ))/2
  let y := ((u:ℤ)-(v:ℤ))/2
  have plus : x+y=(u:ℤ) := by dsimp [x,y]; omega
  have minus : x-y=(v:ℤ) := by dsimp [x,y]; omega
  rw [←plus] at hu
  rw [←minus] at hv
  refine ⟨⟨x,y⟩,?_,?_⟩
  · have H : (⟨x,y⟩ : GaussianInt).norm=(e:ℤ)^2 := by
      change x*x-(-1)*y*y=(e:ℤ)^2
      nlinarith only [hu,hv]
    simp [H]
  · change x*y+y*x=d
    nlinarith only [hu,hv]

theorem gaussian_factor_exists (p : ℕ) (hp : p.Prime) (hs : p%4=1) :
    ∃ π : GaussianInt, π.norm.natAbs=p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,t,h⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  refine ⟨⟨r,t⟩,?_⟩
  rw [GaussianInt.natAbs_norm_eq]
  simpa [pow_two] using h

private theorem factor_conjugate {π : GaussianInt} {p : ℕ} (hπ : π.norm.natAbs=p) :
    (p:GaussianInt)=π*star π := by
  rw [← hπ,← Int.cast_natCast,GaussianInt.abs_natCast_norm,Zsqrtd.norm_eq_mul_conj]

/-- At each index the full exponent is assigned to one of the conjugates.
The hypotheses expressly forbid repeated labels and rational divisors of w. -/
theorem pure_factorization {ι : Type*} [DecidableEq ι] (p n : ι → ℕ)
    (inj : Function.Injective p) (π : ι → GaussianInt) (hp : ∀ i, (p i).Prime)
    (hn : ∀ i, (π i).norm.natAbs=p i) (S : Finset ι) (w : GaussianInt)
    (hN : w.norm.natAbs = ∏ i ∈ S, (p i)^(n i))
    (hfree : ∀ i∈S, ¬(p i:GaussianInt) ∣ w) :
    ∃ (s : ι → Bool) (u : GaussianInt), u.norm.natAbs=1 ∧
      w=u*∏ i ∈ S, (if s i then π i else star (π i))^(n i) := by
  induction S using Finset.induction_on generalizing w with
  | empty => exact ⟨fun _ => true,w,by simpa using hN,by simp⟩
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi] at hN
    have cop : ¬p i ∣ ∏ j ∈ S, p j^n j := by
      apply (hp i).prime.not_dvd_finsetProd
      intro j hj h
      have hh := (Nat.dvd_prime (hp j)).mp ((hp i).dvd_of_dvd_pow h)
      exact hi (by rwa [inj (hh.resolve_left (hp i).ne_one)])
    obtain ⟨k,hk,y,hy,hw⟩ := gaussian_prime_block (hp i) (hn i) cop hN
    let C := (π i)^k*(star (π i))^(n i-k)
    have H : w=C*y := hw
    have extreme : k=0 ∨ k=n i := by
      by_contra! h
      apply hfree i (Finset.mem_insert_self ..)
      have hd : (p i:GaussianInt) ∣ C := by
        rw [factor_conjugate (hn i)]
        exact mul_dvd_mul (dvd_pow_self _ h.1) (dvd_pow_self _ (by omega))
      exact hd.trans (H ▸ dvd_mul_right C y)
    obtain ⟨t,u,un,eq⟩ := ih y hy (fun j hj h =>
      hfree j (Finset.mem_insert_of_mem hj) (h.trans (H ▸ dvd_mul_left y C)))
    let b := decide (k=n i)
    have ck : C=(if b then π i else star (π i))^(n i) := by
      by_cases h : k=n i
      · simp [C,b,h]
      · have hb : b=false := by simp [b,h]
        simp [C,hb,extreme.resolve_right h]
    refine ⟨Function.update t i b,u,un,?_⟩
    rw [H,eq,Finset.prod_insert hi,Function.update_self,ck]
    have tail : (∏ j ∈ S, (if Function.update t i b j then π j else star (π j))^(n j))
        = ∏ j ∈ S, (if t j then π j else star (π j))^(n j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
    rw [tail]
    ac_rfl

theorem primitive_gaussian_of_offset {p e : ℕ} {w : GaussianInt} {d : ℤ}
    (hp : p.Prime) (he : p ∣ e) (h : d.natAbs.Coprime e) (hd : (w*w).im=d) :
    ¬ (p:GaussianInt) ∣ w := by
  rintro ⟨t,wt⟩
  have dv : (p:GaussianInt) ∣ w*w := dvd_mul_of_dvd_left ⟨t,wt⟩ _
  obtain ⟨q,hq⟩ := dv
  have im : d=(p:ℤ)*q.im := by
    rw [←hd,hq,Zsqrtd.im_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,zero_mul,add_zero]
  have pi : (p:ℤ) ∣ d := ⟨_,im⟩
  have pd : p ∣ d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr pi
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd pd he)

noncomputable def gaussPhase (w : GaussianInt) : ℂ := (w:ℂ)/((star w:GaussianInt):ℂ)

theorem gaussPhase_mul (x y : GaussianInt) : gaussPhase (x*y)=gaussPhase x*gaussPhase y := by
  simp only [gaussPhase,star_mul,GaussianInt.toComplex_mul]
  rw [mul_comm ((star y:GaussianInt):ℂ) ((star x:GaussianInt):ℂ),div_mul_div_comm]

theorem gaussPhase_star (x : GaussianInt) : gaussPhase (star x)=(gaussPhase x)⁻¹ := by
  simp [gaussPhase,inv_div]

theorem gaussPhase_pow (x : GaussianInt) (n : ℕ) : gaussPhase (x^n)=(gaussPhase x)^n := by
  induction n with
  | zero => simp [gaussPhase,GaussianInt.toComplex_one]
  | succ n ih => rw [pow_succ,pow_succ,gaussPhase_mul,ih]

theorem gaussPhase_prod {ι : Type*} (S : Finset ι) (f : ι → GaussianInt) :
    gaussPhase (∏ i ∈ S, f i)=∏ i ∈ S, gaussPhase (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gaussPhase,GaussianInt.toComplex_one]
  | insert x S hx ih => simp only [Finset.prod_insert hx,gaussPhase_mul,ih]

theorem gaussPhase_ne_zero {w : GaussianInt} (h : w≠0) : gaussPhase w≠0 := by
  apply div_ne_zero (GaussianInt.toComplex_eq_zero.not.mpr h)
  exact GaussianInt.toComplex_eq_zero.not.mpr (by simpa using h)

/-- The normalized phase is exactly the square of the norm-one
half-sum of roots divided by the center root. -/
theorem gaussPhase_eq_normalized_square {e : ℕ} {w : GaussianInt} (he : 0<e)
    (hn : w.norm.natAbs=e^2) : gaussPhase w=((w:ℂ)/(e:ℂ))^2 := by
  have en : (e:ℂ)≠0 := by exact_mod_cast he.ne'
  have eqn : w.norm=(e:ℤ)^2 := by
    simpa only [GaussianInt.abs_natCast_norm,Nat.cast_pow] using congrArg (fun n : ℕ => (n:ℤ)) hn
  have normC : (w:ℂ)*((star w:GaussianInt):ℂ)=(e:ℂ)^2 := by
    rw [←GaussianInt.toComplex_mul,←Zsqrtd.norm_eq_mul_conj,eqn]
    simp
  have nz : ((star w:GaussianInt):ℂ)≠0 := by intro H; rw [H,mul_zero] at normC; exact (pow_ne_zero 2 en) normC.symm
  rw [gaussPhase,div_pow,pow_two (w:ℂ)]
  apply (div_eq_div_iff nz (pow_ne_zero _ en)).mpr
  rw [← normC]; ring

theorem unit_phase_sign {w : GaussianInt} (h : w.norm.natAbs=1) :
    gaussPhase w=1 ∨ gaussPhase w= -1 := by
  obtain ⟨r,t⟩ := w
  have hb : r*r+t*t=1 := by
    have H := congrArg (fun n : ℕ => (n:ℤ)) h
    rw [GaussianInt.abs_natCast_norm] at H
    change r*r-(-1)*t*t=(1:ℤ) at H
    linarith
  have hr : |r|≤1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [mul_self_nonneg t])
  have ht : |t|≤1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [mul_self_nonneg r])
  let w : GaussianInt := ⟨r,t⟩
  have sq : w*w=1 ∨ w*w= -1 := by
    rcases Int.abs_le_one_iff.mp hr with rfl|rfl|rfl <;>
      rcases Int.abs_le_one_iff.mp ht with rfl|rfl|rfl <;> norm_num at hb <;> decide
  change gaussPhase w=1 ∨ gaussPhase w= -1
  rw [gaussPhase_eq_normalized_square (e:=1) (by decide) (by simpa using h)]
  simp only [Nat.cast_one,div_one,pow_two,← GaussianInt.toComplex_mul]
  rcases sq with h|h <;> simp [h]

theorem integer_phase_projects {e : ℕ} {d : ℤ} {w : GaussianInt} (he : 0<e)
    (hn : w.norm.natAbs=e^2) (hd : (w*w).im=d) :
    let U := Units.mk0 (gaussPhase w) (gaussPhase_ne_zero (w:=w) (by rintro rfl; exact (pow_ne_zero 2 he.ne') (show e^2=0 from hn.symm)))
    Projects U ((d:ℚ)/(e:ℚ)^2) := by
  have eqn : w.norm=(e:ℤ)^2 := by
    simpa only [GaussianInt.abs_natCast_norm,Nat.cast_pow] using congrArg (fun n : ℕ => (n:ℤ)) hn
  have val : gaussPhase w=((w*w:GaussianInt):ℂ)/(e:ℂ)^2 := by
    rw [gaussPhase_eq_normalized_square he hn,div_pow,pow_two (w:ℂ),GaussianInt.toComplex_mul]
  let x := (w*w).re
  have normW : x^2+d^2=(e:ℤ)^4 := by
    have H := Zsqrtd.norm_mul w w
    rw [eqn] at H
    change x*x-(-1)*(w*w).im*(w*w).im=_ at H
    rw [hd] at H
    linear_combination H
  have enq : (e:ℚ)≠0 := by exact_mod_cast he.ne'
  refine ⟨(x:ℚ)/(e:ℚ)^2,?_,Or.inl ?_⟩
  · have H : (x:ℚ)^2+(d:ℚ)^2=(e:ℚ)^4 := by exact_mod_cast normW
    field_simp
    linear_combination H
  · change gaussPhase w=_
    rw [val,GaussianInt.toComplex_def,hd,phase]
    change ((x:ℂ)+(d:ℂ)*Complex.I)/(e:ℂ)^2=_
    push_cast
    ring

#print axioms gaussPhase_eq_normalized_square
#print axioms pure_factorization
#print axioms integer_phase_projects

end GlobalQuartet
