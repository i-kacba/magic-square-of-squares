import MagicSquareResearch.EdgeDenominatorTests

/-! Exact denominator exponent of the unfixed edge at a pole of the quartic parameter. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

theorem pole_edge_valuation {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) {p : ℕ} (hp : p.Prime) (hd : p ∣ R.den) :
    padicValRat p v=2*padicValRat p R := by
  let _ : Fact p.Prime := ⟨hp⟩
  let ord := padicValRat p
  have pos : 0<padicValNat p R.den := Nat.pos_of_ne_zero
    ((dvd_iff_padicValNat_ne_zero R.den_ne_zero).mp hd)
  rw [coupled_den_of_valuation] at pos
  have rn : ord R<0 := by dsimp [ord]; omega
  have r0 : R≠0 := by intro z; simp [ord,z] at rn
  have bad := coupled_denominator_prime q hp hd
  have p8 := (exact_edge_denominator_prime h ht q hp hd).1
  have v2 : ord (2:ℚ)=0 :=
    singleValNatUnit (n:=2) (fun d => by
      have := Nat.le_of_dvd (by decide : 0<2) d
      have := hp.two_le
      omega)
  have v13 : ord (1309:ℚ)=0 := singleValNatUnit (n:=1309)
    (fun d => bad (d.trans (by decide : 1309 ∣ 6545)))
  have dt : ord t=4*ord R := by
    change padicValRat p t=_
    rw [ht,padicValRat.mul (by norm_num) (pow_ne_zero _ r0),padicValRat.pow]
    change ord (1309:ℚ)+4*ord R=_
    omega
  have tn : ord t<0 := by omega
  have t0 : t≠0 := by intro z; simp [ord,z] at tn
  have shift (n : ℤ) (nz : n≠0) : t+(n:ℚ)≠0 ∧ ord (t+(n:ℚ))=ord t := by
    apply singleValAdd t0 (by exact_mod_cast nz)
    have vn : 0≤padicValRat p (n:ℚ) := by rw [padicValRat.of_int]; positivity
    exact tn.trans_le vn
  have h51 := shift 51 (by decide)
  have h4851 := shift 4851 (by decide)
  have h1 := shift (-5049) (by decide)
  have h2 := shift 2499 (by decide)
  have h3 := shift 99 (by decide)
  have h4 := shift (-49) (by decide)
  norm_num only [Int.cast_neg,Int.cast_ofNat] at h51 h4851 h1 h2 h3 h4
  have y0 : y≠0 := by
    intro z
    have e := h.2.2.1
    rw [z,zero_pow (by decide)] at e
    exact (mul_ne_zero (mul_ne_zero t0 h51.1) h4851.1) e.symm
  have cube := congrArg (padicValRat p) h.2.2.1
  rw [padicValRat.pow,padicValRat.mul (mul_ne_zero t0 h51.1) h4851.1,
    padicValRat.mul t0 h51.1] at cube
  have eq : -(t+(-5049))*(t+2499)*(t+99)*(t+(-49))=(2*y*v)^2 := by
    convert h.2.2.2.1 using 1 <;> unfold quartic <;> ring
  have z1 := neg_ne_zero.mpr h1.1
  have z2 := mul_ne_zero z1 h2.1
  have z3 := mul_ne_zero z2 h3.1
  have v0 : v≠0 := by
    intro z
    exact (mul_ne_zero z3 h4.1) (by simpa [z] using eq)
  have va := congrArg (padicValRat p) eq
  rw [padicValRat.mul z3 h4.1,padicValRat.mul z2 h3.1,padicValRat.mul z1 h2.1,
    padicValRat.neg,padicValRat.pow,padicValRat.mul (mul_ne_zero (by norm_num) y0) v0,
    padicValRat.mul (by norm_num) y0] at va
  change 2*ord y=ord t+ord (t+51)+ord (t+4851) at cube
  change ord (t+(-5049))+ord (t+2499)+ord (t+99)+ord (t+(-49))=
    2*(ord 2+ord y+ord v) at va
  change ord v=2*ord R
  linarith only [va,cube,h1.2,h2.2,h3.2,h4.2,h51.2,h4851.2,v2,dt]

/-- Every prime power in the common denominator occurs to exactly twice
that exponent in the reduced denominator of the opposite edge parameter. -/
theorem pole_edge_den_exponent {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) {p : ℕ} (hp : p.Prime) (hd : p ∣ R.den) :
    v.den.factorization p=2*R.den.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ev := pole_edge_valuation h ht q hp hd
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,
    coupled_den_of_valuation,coupled_den_of_valuation,ev]
  omega

def PolePrime (p : ℕ) : Prop :=
  p%8=1 ∧ IsSquare (5:ZMod p) ∧ IsSquare (7:ZMod p) ∧ IsSquare (17:ZMod p) ∧
  ∃ B C : ZMod p, B ≠ 0 ∧ C ≠ 0 ∧ (77:ZMod p)=5*B^4 ∧ (17:ZMod p)=5*C^4

theorem six_square_pole_divisor {v : ℚ} (hl : -25<v) (hu : v<25)
    (hs : SixSquares v) (hn : v^2≠576) :
    ∃ D : ℕ, 1<D ∧ D^2 ∣ v.den ∧
      ∀ p : ℕ, p.Prime → p ∣ D → PolePrime p ∧ v.den.factorization p=2*D.factorization p := by
  obtain ⟨t,y,h,test⟩ := (six_iff_single_cover hl hu).mp hs
  obtain ⟨R,S,U,et,es,eu⟩ := single_cover_fourth_powers h test.1
  have q : CoupledQuartics R S U := ⟨by linear_combination (es-et)/17,by linear_combination (eu-et)/77⟩
  have eq (p) (hp : p.Prime) (hd : p ∣ R.den) := pole_edge_den_exponent h et q hp hd
  refine ⟨R.den,noncollision_on_quartics h et hn,?_,?_⟩
  · apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ R.den_ne_zero) v.den_ne_zero).mp
    intro p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases hd : p ∣ R.den
    · by_cases hp : p.Prime
      · exact le_of_eq (eq p hp hd).symm
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · intro p hp hd
    obtain ⟨_,h8,s5,s7,s17,_⟩ := first_test_denominator_units h et q test.1 hp hd
    exact ⟨⟨h8,s5,s7,s17,(exact_edge_denominator_prime h et q hp hd).2⟩,eq p hp hd⟩

#print axioms pole_edge_valuation
#print axioms pole_edge_den_exponent
#print axioms six_square_pole_divisor
end MagicSquares.Witness.EdgeSieve
