import MagicSquareResearch.ThreePrimeSharedEdgeDyadic

/-! Exact recovery of the simple-prime power from the retained three words. -/
namespace ThreePrimeResidual.SharedEdge
open MagicSquareCenter
open Physical (retained)
open Balanced (Sign sign_mul)

private theorem plane_factor {C B : G} (nz : C.re≠0)
    (cop : EFEComposite.Primitive C) (axis : (B*C).im=0) :
    ∃ k : ℤ, B=(k:G)*star C := by
  rw [Zsqrtd.im_mul] at axis
  have E : C.re∣C.im*B.re := ⟨-B.im,by linear_combination axis⟩
  have cop' : Int.gcd C.re C.im=1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_nat_coprime.mpr cop)
  obtain ⟨k,K⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one E cop'
  have I : B.im=k*(-C.im) := by
    apply mul_left_cancel₀ nz
    rw [K] at axis
    linear_combination axis
  exact ⟨k,by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul,K,I,mul_comm]⟩

private theorem physical_relation {s : Fin 4} (hs : 2 ≤ s.val) (x y : ℤ) :
    ∃ c : ℤ, Sign c ∧ directions x y (retained s 2)=
      directions x y (retained s 0)+c*directions x y (retained s 1) := by
  fin_cases s
  · norm_num at hs
  · norm_num at hs
  · exact ⟨-1,Or.inr rfl,by simp [retained,directions,sub_eq_add_neg]⟩
  · exact ⟨1,Or.inl rfl,by simp [retained,directions]⟩

private theorem projection_sign {a b : ℤ} (h : |a|=|b|) :
    ∃ e : ℤ, Sign e ∧ b=e*a := by
  rcases abs_eq_abs.mp h with h|h
  · exact ⟨1,Or.inl rfl,by simpa using h.symm⟩
  · exact ⟨-1,Or.inr rfl,by rw [h]; ring⟩

private theorem odd_sign {e : ℤ} (H : Sign e) : Odd e := by
  rcases H with rfl|rfl
  · exact odd_one
  · exact odd_one.neg

private theorem three_norm (A B C : G) :
    normZ (A+B+C)≤3*(normZ A+normZ B+normZ C) := by
  simp only [normZ,Zsqrtd.re_add,Zsqrtd.im_add]
  nlinarith only [sq_nonneg (A.re-B.re),sq_nonneg (A.re-C.re),sq_nonneg (B.re-C.re),
    sq_nonneg (A.im-B.im),sq_nonneg (A.im-C.im),sq_nonneg (B.im-C.im)]

private theorem sign_norm {e : ℤ} (h : Sign e) (B : G) :
    normZ ((e:G)*B)=normZ B := by
  rw [normZ_mul]
  rcases h with rfl|rfl <;> norm_num [normZ]

/-- The signed linear combination of the three retained blocks is a
nonzero integer multiple of the conjugate of the simple-prime fourth power.
This in particular bounds the simple prime in terms of the other two. -/
theorem retained_recovery {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {R : G} (NR : normZ R=r) {s : Fin 4} (hs : 2 ≤ s.val) {x y : ℤ}
    {B : Fin 3 → G} {M : ℤ} (N : ∀ i, normZ (B i)=M) (O : ∀ i, Odd (B i).re)
    (fit : ∀ i, |((B i)*R^4).im|=|directions x y (retained s i)|) :
    ∃ (e : Fin 3 → ℤ) (k : ℤ), (∀ i, Sign (e i)) ∧ k≠0 ∧
      (e 0:G)*B 0+(e 1:G)*B 1+(e 2:G)*B 2=(k:G)*star (R^4) ∧
      (r:ℤ)^4≤9*M := by
  obtain ⟨c,C,H⟩ := physical_relation hs x y
  choose e E P using fun i => projection_sign (fit i)
  let a : Fin 3 → ℤ := ![e 0,c*e 1,-e 2]
  have A (i : Fin 3) : Sign (a i) := by
    fin_cases i
    · exact E 0
    · exact sign_mul C (E 1)
    · rcases E 2 with h|h <;> norm_num [Sign,a,h]
  let L := (a 0:G)*B 0+(a 1:G)*B 1+(a 2:G)*B 2
  have scalar (v : ℤ) (Z : G) : (((v:G)*Z).im)=v*Z.im := by simp [Zsqrtd.im_mul]
  have axis : (L*R^4).im=0 := by
    change ((((a 0:G)*B 0+(a 1:G)*B 1+(a 2:G)*B 2)*R^4).im)=0
    simp only [add_mul,mul_assoc,Zsqrtd.im_add,scalar]
    rw [P 2,P 0,P 1] at H
    change e 0*(B 0*R^4).im+(c*e 1)*(B 1*R^4).im+(-e 2)*(B 2*R^4).im=0
    linear_combination -H
  have LR : Odd L.re := by
    change Odd (((a 0:G)*B 0+(a 1:G)*B 1+(a 2:G)*B 2).re)
    simp only [Zsqrtd.re_add,Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
      mul_zero,zero_mul,add_zero]
    exact (((odd_sign (A 0)).mul (O 0)).add_odd ((odd_sign (A 1)).mul (O 1))).add_odd
      ((odd_sign (A 2)).mul (O 2))
  have L0 : L.re≠0 := by
    intro z
    simpa [z] using LR
  obtain ⟨k,K⟩ := plane_factor (SharedCornerBalanced.prime_axes hr ro NR (by decide : 0<4)).1
    (FullPrime.primitive_gaussian_power hr ro NR 4) axis
  have k0 : k≠0 := by
    intro z
    apply L0
    simp [K,z]
  refine ⟨a,k,A,k0,K,?_⟩
  have Bnd : normZ L≤9*M := by
    unfold L
    have H := three_norm ((a 0:G)*B 0) ((a 1:G)*B 1) ((a 2:G)*B 2)
    rw [sign_norm (A 0),sign_norm (A 1),sign_norm (A 2),N 0,N 1,N 2] at H
    linarith only [H]
  have Ln : normZ L=k^2*(r:ℤ)^4 := by
    rw [K,normZ_mul,normZ_star,normZ_pow,NR]
    simp [normZ]
  have k1 : (1:ℤ)≤k^2 := by
    have := sq_pos_of_ne_zero k0
    omega
  exact (by rw [←one_mul ((r:ℤ)^4),Ln]; exact mul_le_mul_of_nonneg_right k1 (by positivity) :
    (r:ℤ)^4≤normZ L).trans Bnd

#print axioms retained_recovery
end ThreePrimeResidual.SharedEdge

