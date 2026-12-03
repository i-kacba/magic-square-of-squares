import MagicSquareResearch.EdgePoleNumeratorPrimes

/-! Sharp prime thresholds for the two quartics and the first signed square. -/
namespace MagicSquares.Witness.EdgeSieve.FinitePole

private def quarticTest (p : ℕ) (a b : ℤ) := b%(p:ℤ)=0 ∨
    b^((p-1)/4)%(p:ℤ)=a^((p-1)/4)%(p:ℤ)

private def threeTests (p : ℕ) (a b c k : ℤ) :=
    quarticTest p a b ∧ quarticTest p a c ∧
    (k%(p:ℤ)=0 ∨ k^((p-1)/2)%(p:ℤ)=1%(p:ℤ))

private instance (p : ℕ) (a b c k : ℤ) : Decidable (threeTests p a b c k) := by
  unfold threeTests quarticTest
  infer_instance

private theorem necessary {p : ℕ} (hp : p.Prime) (res : p%8=1) {a b c k : ℤ}
    (pair : FourthPair p a b a c) (sq : IsSquare (k:ZMod p)) : threeTests p a b c k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have reduce {u v : ℤ} (e : (u:ZMod p)=v) : u%(p:ℤ)=v%(p:ℤ) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mp e
  have zero_mod {u : ℤ} (e : (u:ZMod p)=0) : u%(p:ℤ)=0 := by
    simpa using reduce (v:=0) (by simpa using e)
  have fourth {b : ℤ} {x : ZMod p} (eq : (a:ZMod p)*x^4=b) : quarticTest p a b := by
    by_cases zero : x=0
    · exact Or.inl (zero_mod (by simpa [zero] using eq.symm))
    · right
      apply reduce
      push_cast
      rw [←eq,mul_pow,←pow_mul,show 4*((p-1)/4)=p-1 by omega,ZMod.pow_card_sub_one_eq_one zero,mul_one]
  obtain ⟨x,y,hx,hy⟩ := pair
  refine ⟨fourth hx,fourth hy,?_⟩
  obtain ⟨w,W⟩ := sq.exists_sq
  by_cases zero : w=0
  · exact Or.inl (zero_mod (by simpa [zero] using W))
  · right
    apply reduce
    push_cast
    rw [W,←pow_mul,show 2*((p-1)/2)=p-1 by omega,ZMod.pow_card_sub_one_eq_one zero]

private def admissible (p : ℕ) := 1<p ∧ ((p≤67 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 67))
private instance (p : ℕ) : Decidable (admissible p) := by unfold admissible; infer_instance

private theorem prime_admissible {p : ℕ} (hp : p.Prime) : admissible p := by
  refine ⟨hp.one_lt,?_⟩
  by_cases small : p≤67
  · exact Or.inl ⟨small,hp⟩
  · exact Or.inr (hp.coprime_iff_not_dvd.mpr (fun d => small (hp.dvd_factorial.mp d)))

private def sieveRow (p : ℕ) := admissible p →
    (p<3049 → ¬threeTests p 5 3 63 (-945)) ∧
    ¬threeTests p 77 (-3) 960 (-385) ∧ (p<3137 → ¬threeTests p 17 (-63) (-960) 1785)

private instance (p : ℕ) : Decidable (sieveRow p) := by unfold sieveRow; infer_instance

set_option maxRecDepth 20000 in
private theorem table (block : Fin 15) : ∀ i : Fin 37, sieveRow (8*(37*block.val+i.val)+1) := by
  fin_cases block <;> decide +kernel

theorem finite_prime_minima {p : ℕ} (hp : p.Prime) (res : p%8=1) :
    (FourthPair p 5 3 5 63 → IsSquare (-945:ZMod p) → 3049≤p) ∧
    (FourthPair p 77 (-3) 77 960 → IsSquare (-385:ZMod p) → 4441≤p) ∧
    (FourthPair p 17 (-63) 17 (-960) → IsSquare (1785:ZMod p) → 3137≤p) := by
  by_cases big : 4441≤p
  · exact ⟨fun _ _ => by omega,fun _ _ => big,fun _ _ => by omega⟩
  let block : Fin 15 := ⟨(p/8)/37,by omega⟩
  let i : Fin 37 := ⟨(p/8)%37,Nat.mod_lt _ (by decide)⟩
  have eq : 8*(37*block.val+i.val)+1=p := by dsimp [i,block]; omega
  have tab := table block i
  rw [eq] at tab
  obtain ⟨a,b,c⟩ := tab (prime_admissible hp)
  refine ⟨fun pair sq => ?_,fun pair sq => ?_,fun pair sq => ?_⟩
  · by_contra! h
    exact a h (necessary hp res pair (k:= -945) (by push_cast; exact sq))
  · exact (b (necessary hp res pair (k:= -385) (by push_cast; exact sq))).elim
  · by_contra! h
    exact c h (necessary hp res pair (k:=1785) (by push_cast; exact sq))

set_option maxRecDepth 20000 in
theorem finite_prime_controls :
    (Nat.Prime 3049 ∧ 3049%8=1 ∧ FourthPair 3049 5 3 5 63 ∧ IsSquare (-945:ZMod 3049)) ∧
    (Nat.Prime 4441 ∧ 4441%8=1 ∧ FourthPair 4441 77 (-3) 77 960 ∧ IsSquare (-385:ZMod 4441)) ∧
    (Nat.Prime 3137 ∧ 3137%8=1 ∧ FourthPair 3137 17 (-63) 17 (-960) ∧ IsSquare (1785:ZMod 3137)) := by
  exact ⟨⟨by decide,by decide,⟨251,160,by decide,by decide⟩,790,by decide⟩,
    ⟨by decide,by decide,⟨1104,1270,by decide,by decide⟩,1961,by decide⟩,
    ⟨by decide,by decide,⟨27,152,by decide,by decide⟩,615,by decide⟩⟩

#print axioms finite_prime_minima
#print axioms finite_prime_controls
end MagicSquares.Witness.EdgeSieve.FinitePole
