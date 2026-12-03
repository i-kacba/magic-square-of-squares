import MagicSquareResearch.EdgePolePrimeMinimum

/-! Fourth-power residue conditions at the three numerator coordinates. -/
namespace MagicSquares.Witness.EdgeSieve

def FourthPair (p : ℕ) (a b c d : ℤ) := ∃ x y : ZMod p,
  (a:ZMod p)*x^4=b ∧ (c:ZMod p)*y^4=d

theorem quartic_numerator_residues {R S U : ℚ} (q : CoupledQuartics R S U)
    {p : ℕ} (hp : p.Prime) (hd : ¬p∣R.den) :
    (p∣R.num.natAbs → FourthPair p 5 3 5 63) ∧
    (p∣S.num.natAbs → FourthPair p 77 (-3) 77 960) ∧
    (p∣U.num.natAbs → FourthPair p 17 (-63) 17 (-960)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let D : ZMod p := R.den
  let A : ZMod p := R.num
  let B : ZMod p := S.num
  let C : ZMod p := U.num
  have dn : D≠0 := fun h => hd ((ZMod.natCast_eq_zero_iff R.den p).mp h)
  obtain ⟨x,y⟩ := coupled_integral_equations q
  have E := congrArg (fun z : ℤ => (z:ZMod p)) x
  have F := congrArg (fun z : ℤ => (z:ZMod p)) y
  push_cast at E F
  change 77*A^4+3*D^4=5*B^4 at E
  change 17*A^4+63*D^4=5*C^4 at F
  have G : 77*C^4=17*B^4+960*D^4 := by
    have H := congrArg (fun z : ℤ => (z:ZMod p))
      (show 77*U.num^4=17*S.num^4+960*(R.den:ℤ)^4 by linarith only [x,y])
    push_cast at H
    exact H
  have red (n : ℤ) (hh : p∣n.natAbs) : (n:ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr (Int.natCast_dvd.mpr hh)
  refine ⟨?_,?_,?_⟩
  · intro h
    have a0 : A=0 := red _ h
    refine ⟨B/D,C/D,?_,?_⟩
    · norm_num only [Int.cast_ofNat]; field_simp [dn]; simpa [a0,mul_comm] using E.symm
    · norm_num only [Int.cast_ofNat]; field_simp [dn]; simpa [a0,mul_comm] using F.symm
  · intro h
    have b0 : B=0 := red _ h
    refine ⟨A/D,C/D,?_,?_⟩
    · norm_num only [Int.cast_neg,Int.cast_ofNat]; field_simp [dn]
      rw [b0] at E
      linear_combination E
    · norm_num only [Int.cast_ofNat]; field_simp [dn]; simpa [b0,mul_comm] using G
  · intro h
    have c0 : C=0 := red _ h
    refine ⟨A/D,B/D,?_,?_⟩
    · norm_num only [Int.cast_neg,Int.cast_ofNat]; field_simp [dn]
      rw [c0] at F
      linear_combination F
    · norm_num only [Int.cast_neg,Int.cast_ofNat]; field_simp [dn]
      rw [c0] at G
      linear_combination -G

private def powerCheck (p : ℕ) (a b : ℤ) := (b:ZMod p)=0 ∨
    (b:ZMod p)^((p-1)/4)=(a:ZMod p)^((p-1)/4)

private instance (p : ℕ) (a b : ℤ) : Decidable (powerCheck p a b) := by
  unfold powerCheck
  infer_instance

private theorem residue_check {p : ℕ} (hp : p.Prime) (res : p%8=1)
    {a b : ℤ} {x : ZMod p} (eq : (a:ZMod p)*x^4=b) : powerCheck p a b := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases xn : x=0
  · exact Or.inl (by simpa [xn] using eq.symm)
  · right
    rw [←eq,mul_pow,←pow_mul,show 4*((p-1)/4)=p-1 by omega,ZMod.pow_card_sub_one_eq_one xn,mul_one]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_numerator_prime_table : ∀ i : Fin 65, let p:=8*i.val+1
    p.Prime → (p<17 → False) ∧
      ¬(powerCheck p 77 (-3) ∧ powerCheck p 77 960) ∧
      (p<41 → ¬(powerCheck p 17 (-63) ∧ powerCheck p 17 (-960))) := by decide +kernel

/-- Sharp lower bounds for the three numerator residue tests at primes
congruent to one modulo eight. -/
theorem quartic_numerator_prime_minima {p : ℕ} (hp : p.Prime) (res : p%8=1) :
    17≤p ∧ (FourthPair p 77 (-3) 77 960 → 521≤p) ∧
      (FourthPair p 17 (-63) 17 (-960) → 41≤p) := by
  by_cases large : 521≤p
  · exact ⟨by omega,fun _ => large,fun _ => by omega⟩
  let i : Fin 65 := ⟨p/8,by omega⟩
  have eq : 8*i.val+1=p := by dsimp [i]; omega
  have tab := small_numerator_prime_table i
  dsimp only at tab
  rw [eq] at tab
  obtain ⟨a,b,c⟩ := tab hp
  refine ⟨le_of_not_gt a,?_,?_⟩
  · rintro ⟨x,y,hx,hy⟩
    exact (b ⟨residue_check hp res hx,residue_check hp res hy⟩).elim
  · rintro ⟨x,y,hx,hy⟩
    by_contra! h
    exact c h ⟨residue_check hp res hx,residue_check hp res hy⟩

set_option maxRecDepth 10000 in
theorem numerator_residue_controls :
    (Nat.Prime 17 ∧ 17%8=1 ∧ FourthPair 17 5 3 5 63) ∧
    (Nat.Prime 521 ∧ 521%8=1 ∧ FourthPair 521 77 (-3) 77 960) ∧
    (Nat.Prime 41 ∧ 41%8=1 ∧ FourthPair 41 17 (-63) 17 (-960)) := by
  exact ⟨⟨by decide,by decide,6,2,by decide,by decide⟩,
    ⟨by decide,by decide,36,147,by decide,by decide⟩,
    ⟨by decide,by decide,16,3,by decide,by decide⟩⟩

theorem quartic_prime_bounds {R S U : ℚ} (q : CoupledQuartics R S U)
    (pole : ∀ p : ℕ, p.Prime → p∣R.den → PolePrime p)
    {p : ℕ} (hp : p.Prime) (res : p%8=1) :
    (p∣R.den → 1409≤p) ∧ (p∣R.num.natAbs → 17≤p) ∧
    (p∣S.num.natAbs → 521≤p) ∧ (p∣U.num.natAbs → 41≤p) := by
  obtain ⟨ds,du⟩ := coupled_common_denominator q
  obtain ⟨a,b,c⟩ := quartic_numerator_prime_minima hp res
  have promote (z : ℚ) (dz : R.den=z.den) (hz : p∣z.num.natAbs) : ¬p∣R.den :=
    fun d => hp.not_dvd_one (z.reduced.gcd_eq_one ▸ Nat.dvd_gcd hz (dz ▸ d))
  refine ⟨fun d => pole_prime_minimum hp (pole p hp d),fun _ => a,?_,?_⟩
  · intro pb
    exact b ((quartic_numerator_residues q hp (promote S ds pb)).2.1 pb)
  · intro pc
    exact c ((quartic_numerator_residues q hp (promote U du pc)).2.2 pc)

#print axioms quartic_prime_bounds
#print axioms quartic_numerator_prime_minima
#print axioms numerator_residue_controls

#print axioms quartic_numerator_residues
end MagicSquares.Witness.EdgeSieve
