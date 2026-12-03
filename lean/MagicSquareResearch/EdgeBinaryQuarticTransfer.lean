import MagicSquareResearch.EdgeBinaryQuarticLink

/-! The two quartic prime groups and the first physical endpoint bit. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open MagicSquares.Witness.SmoothEdge GlobalQuartet

private theorem fourth_coordinate_prime {p c : ℕ} (hp : p.Prime) (cp : 0 < c) (size : c < p^4)
    {R : ℚ} (rn : R ≠ 0) :
    let v := padicValRat p ((c : ℚ)*R^4)
    (v < 0 ↔ p ∣ R.den) ∧ (4 ≤ v ↔ p ∣ R.num.natAbs) := by
  intro v
  let _ : Fact p.Prime := ⟨hp⟩
  have n0 : R.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr rn)
  have hc : padicValNat p c < 4 := by
    by_contra! h
    exact (not_le_of_gt size) (Nat.le_of_dvd cp ((padicValNat_dvd_iff 4 c).mpr (Or.inr h)))
  have E : v = (padicValNat p c : ℤ) +
      4*((padicValNat p R.num.natAbs : ℤ)-(padicValNat p R.den : ℤ)) := by
    change padicValRat p ((c : ℚ)*R^4) = _
    rw [padicValRat.mul (by exact_mod_cast cp.ne') (pow_ne_zero _ rn), padicValRat.pow, padicValRat.of_nat]
    rfl
  by_cases pn : p ∣ R.num.natAbs
  · have no : ¬ p ∣ R.den := fun d =>
      hp.not_dvd_one (R.reduced.gcd_eq_one ▸ Nat.dvd_gcd pn d)
    have pos := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero n0).mp pn)
    rw [padicValNat.eq_zero_of_not_dvd no] at E
    simp [pn, no]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd pn] at E
    by_cases pd : p ∣ R.den
    · have pos := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero R.den_ne_zero).mp pd)
      simp [pn, pd]
      omega
    · rw [padicValNat.eq_zero_of_not_dvd pd] at E
      simp [pn, pd]
      omega

/-- On the selected upper lift, the denominator and first numerator share
one corner-product sign. The other two numerator factors share the other. -/
theorem quartic_prime_groups_of_signed_lift {p f : ℕ} (hp : p.Prime) (large : 17 ≤ p)
    (fp : 0 < f) (pf : p ∣ f) {v t y R S U : ℚ} {A B C : ℤ}
    (az : (A : ZMod p) ≠ 0) (hy : y ≠ 0)
    (cubic : y^2 = t*(t+51)*(t+4851)) (quart : quartic t = (2*y*v)^2)
    (ht : t = 1309*R^4) (hs : t+51 = 85*S^4) (hu : t+4851 = 385*U^4)
    (ha : signedA t y = (A : ℚ)/(f : ℚ)^2)
    (hb : signedB t y = (B : ℚ)/(f : ℚ)^2)
    (hc : signedC t y = (C : ℚ)/(f : ℚ)^2) :
    let a : ZMod p := A
    let b : ZMod p := B
    let c : ZMod p := C
    (p ∣ R.den ↔ b=a ∧ c=a) ∧
    (p ∣ R.num.natAbs ↔ b= -a ∧ c= -a) ∧
    (p ∣ S.num.natAbs ↔ b= -a ∧ c=a) ∧
    (p ∣ U.num.natAbs ↔ b=a ∧ c= -a) ∧
    ((p ∣ R.den ∨ p ∣ R.num.natAbs) ↔ b=c) := by
  intro a b c
  have f0 : (f : ℚ) ≠ 0 := by exact_mod_cast fp.ne'
  have P := reconstructed_pairs hy cubic quart
  change Paired v |signedA t y| |signedB t y| |signedC t y| at P
  simp only [Paired, sq_abs] at P
  have ab : B^2-A^2=51*(f : ℤ)^4 := by
    have H : (signedB t y)^2-(signedA t y)^2=51 := by linear_combination P.2.1-P.1
    rw [ha,hb,div_pow,div_pow,←sub_div] at H
    exact_mod_cast (show (B : ℚ)^2-(A : ℚ)^2=51*(f : ℚ)^4 by
      have h := (div_eq_iff (by positivity : ((f : ℚ)^2)^2 ≠ 0)).mp H
      linear_combination h)
  have ac : C^2-A^2=4851*(f : ℤ)^4 := by
    have H : (signedC t y)^2-(signedA t y)^2=4851 := by linear_combination P.2.2-P.1
    rw [ha,hc,div_pow,div_pow,←sub_div] at H
    exact_mod_cast (show (C : ℚ)^2-(A : ℚ)^2=4851*(f : ℚ)^4 by
      have h := (div_eq_iff (by positivity : ((f : ℚ)^2)^2 ≠ 0)).mp H
      linear_combination h)
  obtain ⟨T,S',U'⟩ := signed_upper_products hy cubic
  rw [ha,hb,hc] at T S' U'
  have E (x y z w : ℤ) :
      ((x:ℚ)/(f:ℚ)^2+(y:ℚ)/(f:ℚ)^2)*((z:ℚ)/(f:ℚ)^2+(w:ℚ)/(f:ℚ)^2) =
      ((((x+y:ℤ):ℚ))*((z+w:ℤ):ℚ))/(f:ℚ)^4 := by
    push_cast
    field_simp [f0]
  obtain ⟨pole, zero, middle, last⟩ := signed_product_branches hp large fp pf az ab ac
    (T.trans (E A B A C)) (S'.trans (E A B B C)) (U'.trans (E A C B C))
  have p4 : 4851 < p^4 := (by decide : 4851 < 17^4).trans_le (Nat.pow_le_pow_left large _)
  have rn : R ≠ 0 := by
    intro z
    rw [z] at ht
    norm_num at ht
    exact hy ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simp [cubic, ht]))
  have sn : S ≠ 0 := by
    intro z
    rw [z] at hs
    norm_num at hs
    exact hy ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simp [cubic, hs]))
  have un : U ≠ 0 := by
    intro z
    rw [z] at hu
    norm_num at hu
    exact hy ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simp [cubic, hu]))
  have qR := fourth_coordinate_prime hp (by decide : 0 < 1309) ((by decide : 1309 < 4851).trans p4) rn
  have qS := fourth_coordinate_prime hp (by decide : 0 < 85) ((by decide : 85 < 4851).trans p4) sn
  have qU := fourth_coordinate_prime hp (by decide : 0 < 385) ((by decide : 385 < 4851).trans p4) un
  rw [ht] at pole zero
  rw [hs] at middle
  rw [hu] at last
  have D := qR.1.symm.trans pole
  have P₀ := qR.2.symm.trans zero
  refine ⟨D,P₀,qS.2.symm.trans middle,qU.2.symm.trans last,?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have red := congrArg (fun z : ℤ => (z : ZMod p)) ab
  push_cast at red
  rw [(ZMod.natCast_eq_zero_iff f p).mpr pf] at red
  have b2 : b^2=a^2 := by
    change (B : ZMod p)^2=(A : ZMod p)^2
    simpa only [zero_pow (by decide : 4 ≠ 0), mul_zero, sub_eq_zero] using red
  have H : (b-a)*(b+a)=0 := by linear_combination b2
  have signs : b=a ∨ b= -a := (mul_eq_zero.mp H).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rw [D,P₀]
  constructor
  · intro h
    rcases h with ⟨B,C⟩ | ⟨B,C⟩ <;> exact B.trans C.symm
  · intro same
    rcases signs with sign | sign
    · exact Or.inl ⟨sign,same.symm.trans sign⟩
    · exact Or.inr ⟨sign,same.symm.trans sign⟩

/-- Switching one of the two global product signs switches the first
physical bit. Switching both keeps it. -/
theorem signed_corner_equality {F : Type*} [Field F] {B C : F}
    (two : (2 : F) ≠ 0) (nz : C ≠ 0) (sq : B^2=C^2) (s t : Bool) :
    ((signInt s : F)*B=(signInt t : F)*C) ↔ ((B=C) ↔ s=t) := by
  have ne : C ≠ -C := by
    intro h
    exact mul_ne_zero two nz (by linear_combination h)
  have roots : B=C ∨ B= -C := by
    have H : (B-C)*(B+C)=0 := by linear_combination sq
    exact (mul_eq_zero.mp H).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have opp : B= -C ↔ B≠C := by
    refine ⟨fun h k => ne (k.symm.trans h), fun no => roots.resolve_left no⟩
  cases s <;> cases t
  · simp [signInt]
  · simpa [signInt] using (neg_eq_iff_eq_neg.trans opp)
  · simpa [signInt] using opp
  · simp [signInt]

/-- The second branch comparison contains a cross-corner root sign which
is invisible to the endpoint indices. Here i is the residue of the Gaussian
imaginary unit and s is the sign in the opposite edge's root ratio. -/
theorem edge_cross_ratio {F : Type*} [Field F] {i x₀ x₁ x₃ y₃ s : F}
    (two : (2 : F) ≠ 0) (i2 : i^2= -1) (x0 : x₀ ≠ 0) (s0 : s ≠ 0)
    (x1 : x₁^2= -(x₀^2)) (x3 : x₃^2=2*x₀^2) (y3 : y₃=s*i*x₃) :
    let ξ := x₁/(i*x₀)
    ξ^2=1 ∧ (2*x₀*x₁)/(x₃*y₃)=ξ/s := by
  intro ξ
  have i0 : i ≠ 0 := by
    intro z
    rw [z] at i2
    exact (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0)) (by simpa using i2.symm)
  constructor
  · change (x₁/(i*x₀))^2 = 1
    rw [div_pow,mul_pow,i2,x1,neg_one_mul]
    exact div_self (neg_ne_zero.mpr (pow_ne_zero _ x0))
  · have den : x₃*y₃ = (2*x₀)*(s*i*x₀) := by
      calc
        x₃*y₃ = (s*i)*x₃^2 := by rw [y3]; ring
        _ = _ := by rw [x3]; ring
    change (2*x₀*x₁)/(x₃*y₃)=(x₁/(i*x₀))/s
    rw [den]
    field_simp [two,i0,x0,s0] <;> ring

/-- If exactly three endpoint classes are used, one of the two first-bit
fibres has only one available class. Both quartic factors in that fibre
must therefore use the same physical triple, up to simultaneous conjugation. -/
theorem three_classes_force_a_merge (used : Finset (Bool × Bool)) (h : used.card = 3) :
    ∃ b : Bool, ∀ {s t : Bool}, (b,s) ∈ used → (b,t) ∈ used → s=t := by
  by_contra! no
  have all_in : ∀ a : Bool × Bool, a ∈ used := by
    rintro ⟨b,t⟩
    obtain ⟨s,u,hs,hu,ne⟩ := no b
    cases t <;> cases s <;> cases u <;> first | exact hs | exact hu | exact (ne rfl).elim
  rw [Finset.eq_univ_of_forall all_in] at h
  simp at h

#print axioms quartic_prime_groups_of_signed_lift
#print axioms signed_corner_equality
#print axioms edge_cross_ratio
#print axioms three_classes_force_a_merge

end MagicSquareCenter.EdgeBinaryQuartic
