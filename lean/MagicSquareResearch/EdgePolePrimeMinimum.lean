import MagicSquareResearch.EdgePoleCenterDen

/-! Exact minimum for the necessary pole prime conditions. -/
namespace MagicSquares.Witness.EdgeSieve

private def powerTest (p : ℕ) : Prop :=
  (5:ZMod p)^((p-1)/2)=1 ∧ (7:ZMod p)^((p-1)/2)=1 ∧ (17:ZMod p)^((p-1)/2)=1 ∧
  (77:ZMod p)^((p-1)/4)=(5:ZMod p)^((p-1)/4) ∧
  (17:ZMod p)^((p-1)/4)=(5:ZMod p)^((p-1)/4)

private instance (p : ℕ) : Decidable (powerTest p) := by unfold powerTest; infer_instance

private theorem pole_passes {p : ℕ} (hp : p.Prime) (H : PolePrime p) : powerTest p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨res,s5,s7,s17,B,C,B0,C0,eB,eC⟩ := H
  have two : 2*((p-1)/2)=p-1 := by omega
  have four : 4*((p-1)/4)=p-1 := by omega
  have sq (x : ZMod p) (x0 : x≠0) (s : IsSquare x) : x^((p-1)/2)=1 := by
    obtain ⟨r,rr⟩ := (isSquare_iff_exists_sq _).mp s
    have r0 : r≠0 := by rintro rfl; simp_all
    rw [rr,←pow_mul,two,ZMod.pow_card_sub_one_eq_one r0]
  have n0 (n : ℕ) (np : n.Prime) (ne : p≠n) : (n:ZMod p)≠0 := by
    intro z
    exact ne ((Nat.dvd_prime np).mp ((ZMod.natCast_eq_zero_iff n p).mp z) |>.resolve_left hp.ne_one)
  have f5 : (5:ZMod p)≠0 := n0 5 (by decide) (by omega)
  have f7 : (7:ZMod p)≠0 := n0 7 (by decide) (by omega)
  have f17 : (17:ZMod p)≠0 := by
    rw [eC]
    exact mul_ne_zero f5 (pow_ne_zero _ C0)
  have fourth (x : ZMod p) (xn : x≠0) : (5*x^4)^((p-1)/4)=(5:ZMod p)^((p-1)/4) := by
    rw [mul_pow,←pow_mul,four,ZMod.pow_card_sub_one_eq_one xn,mul_one]
  exact ⟨sq _ f5 s5,sq _ f7 s7,sq _ f17 s17,eB ▸ fourth B B0,eC ▸ fourth C C0⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem small_prime_table : ∀ i : Fin 176, let p:=8*i.val+1
    p.Prime → ¬ powerTest p := by decide +kernel

/-- 1409 is the least prime meeting the pole residue conditions. -/
theorem pole_prime_minimum {p : ℕ} (hp : p.Prime) (H : PolePrime p) : 1409≤p := by
  by_contra! h
  have res := H.1
  let i : Fin 176 := ⟨p/8,by omega⟩
  have eq : 8*i.val+1=p := by dsimp [i]; omega
  have tab := small_prime_table i
  dsimp only at tab
  rw [eq] at tab
  exact tab hp (pole_passes hp H)

theorem minimum_residue_control : Nat.Prime 1409 ∧ PolePrime 1409 := by
  obtain ⟨p,mod,b,c,f,g,_,h⟩ := denominator_residue_control
  refine ⟨p,mod, (isSquare_iff_exists_sq _).mpr ⟨249,f⟩,
    (isSquare_iff_exists_sq _).mpr ⟨362,g⟩,(isSquare_iff_exists_sq _).mpr ⟨342,h⟩,
    55,43,by decide,by decide,b,c⟩

#print axioms pole_prime_minimum
#print axioms minimum_residue_control
end MagicSquares.Witness.EdgeSieve
