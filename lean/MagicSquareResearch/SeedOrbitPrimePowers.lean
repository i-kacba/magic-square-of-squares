import MagicSquareResearch.SeedOrbitGroup

/-! Congruences for the three square tests on the unit-abscissa ladder. -/
namespace MagicSquareCoupledAbscissa.SeedOrbit

/-- Homogeneous abscissa on the special fiber when the curve coefficient vanishes. -/
def Scaled (m : ℕ) (p : Coord) (n : ℕ) : Prop :=
  ∃ u : (ZMod m)ˣ, (p.1 : ZMod m) = u ∧ (p.2 : ZMod m) = (n : ZMod m)^2*u

private theorem scaled_double {m n : ℕ} {a b : ℤ} {p : Coord}
    (ka : (a : ZMod m)^2 = 0) {B : (ZMod m)ˣ} (kb : (b : ZMod m) = B)
    (h : Scaled m p n) : Scaled m (double a b p) (2*n) := by
  obtain ⟨u,hx,hv⟩ := h
  refine ⟨B^4*u^4,?_,?_⟩ <;> dsimp only [double] <;> push_cast <;> rw [ka,kb,hx,hv] <;> ring

private theorem scaled_adjacent {m n : ℕ} {a b : ℤ} {p q : Coord}
    (ka : (a : ZMod m)^2 = 0) {B : (ZMod m)ˣ} (kb : (b : ZMod m) = B)
    (h : Scaled m p n) (j : Scaled m q (n+1)) :
    Scaled m (addAdjacent a b p q) (2*n+1) := by
  obtain ⟨u,hx,hv⟩ := h
  obtain ⟨v,jx,jv⟩ := j
  push_cast at jv
  refine ⟨B^4*u^2*v^2,?_,?_⟩ <;> dsimp only [addAdjacent] <;> push_cast <;>
    rw [kb,hx,jx,hv,jv] <;> try rw [ka]
  all_goals ring

theorem ladder_scaled (m : ℕ) (a b : ℤ) (ka : (a : ZMod m)^2 = 0)
    (kb : IsUnit (b : ZMod m)) (bits : List Bool) :
    Scaled m (ladder a b bits).1 (index bits) ∧ Scaled m (ladder a b bits).2 (index bits+1) := by
  obtain ⟨B,hB⟩ := kb
  induction bits with
  | nil => exact ⟨⟨1,by simp [ladder],by simp [ladder,index]⟩,⟨1,by simp [ladder],by simp [ladder,index]⟩⟩
  | cons bit bits ih =>
    have mid := scaled_adjacent ka hB.symm ih.1 ih.2
    cases bit
    · exact ⟨scaled_double ka hB.symm ih.1,mid⟩
    · exact ⟨mid,by simpa only [ladder,index,ite_true,show 2*(index bits+1)=2*index bits+1+1 by omega] using scaled_double ka hB.symm ih.2⟩

private theorem test_integral {x : ℚ} {a b k : ℤ} {p : Coord}
    (bz : b ≠ 0) (vz : p.2 ≠ 0) (hp : x^2=(p.1:ℚ)/p.2)
    (hs : IsSquare (center x ((a:ℚ)/b)+k*(8*x^2*((a:ℚ)/b)))) :
    IsSquare (2*(p.1+p.2)*(a^2*p.2+b^2*p.1)+k*8*a*b*p.1*p.2) := by
  have B : (b:ℚ)≠0 := by exact_mod_cast bz
  have V : (p.2:ℚ)≠0 := by exact_mod_cast vz
  have eq : ((2*(p.1+p.2)*(a^2*p.2+b^2*p.1)+k*8*a*b*p.1*p.2:ℤ):ℚ) =
      (center x ((a:ℚ)/b)+k*(8*x^2*((a:ℚ)/b)))*(b*p.2:ℚ)^2 := by
    unfold center
    rw [hp]
    push_cast
    field_simp
    ring
  apply Rat.isSquare_intCast_iff.mp
  rw [eq]
  exact hs.mul (IsSquare.sq _)

private theorem test_normalized {m n : ℕ} {a b k : ℤ} {p : Coord}
    (ka : (a : ZMod m)^2=0) {B : (ZMod m)ˣ} (kb : (b : ZMod m)=B)
    (h : Scaled m p n)
    (hs : IsSquare (2*(p.1+p.2)*(a^2*p.2+b^2*p.1)+k*8*a*b*p.1*p.2)) :
    IsSquare (2*(1+(n:ZMod m)^2)+(k:ZMod m)*8*((a:ZMod m)*↑B⁻¹)*n^2) := by
  obtain ⟨u,hx,hv⟩ := h
  obtain ⟨r,hr⟩ := hs
  have eq := congrArg (Int.castRingHom (ZMod m)) hr
  simp only [map_add,map_mul,map_pow,Int.coe_castRingHom] at eq
  push_cast at eq
  rw [hx,hv,ka,kb] at eq
  refine ⟨(r:ZMod m)*↑B⁻¹*↑u⁻¹,?_⟩
  calc
    _ = (2*((u:ZMod m)+(n:ZMod m)^2*u)*(0*((n:ZMod m)^2*u)+(B:ZMod m)^2*u)+
        (k:ZMod m)*8*a*B*u*((n:ZMod m)^2*u))*(↑B⁻¹*↑u⁻¹)^2 := by
      have hb : (B:ZMod m)*↑B⁻¹=1 := B.mul_inv
      have hu : (u:ZMod m)*↑u⁻¹=1 := u.mul_inv
      linear_combination (norm := ring) -(2*(1+(n:ZMod m)^2))*((B:ZMod m)*↑B⁻¹+1)*hb
        -(2*(1+(n:ZMod m)^2)*(B:ZMod m)^2*(↑B⁻¹:ZMod m)^2)*((u:ZMod m)*↑u⁻¹+1)*hu
        -((k:ZMod m)*8*a*(↑B⁻¹:ZMod m)*(n:ZMod m)^2)*hb
        -((k:ZMod m)*8*a*(↑B⁻¹:ZMod m)*(n:ZMod m)^2*(B:ZMod m)*↑B⁻¹)*((u:ZMod m)*↑u⁻¹+1)*hu
    _ = _ := by rw [eq]; ring

theorem full_lift_sieve {m : ℕ} {a b : ℤ} (bz : b ≠ 0) (ka : (a : ZMod m)^2=0)
    (B : (ZMod m)ˣ) (kb : (b : ZMod m)=B) (bits : List Bool)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (hv : (ladder a b bits).1.2 ≠ 0)
    (hp : x^2=((ladder a b bits).1.1:ℚ)/(ladder a b bits).1.2) :
    ∀ k : ℤ, k=0 ∨ k=1 ∨ k= -1 →
      IsSquare (2*(1+(index bits:ZMod m)^2)+(k:ZMod m)*8*((a:ZMod m)*↑B⁻¹)*(index bits)^2) := by
  intro k hk
  apply test_normalized ka kb (ladder_scaled m a b ka ⟨B,kb.symm⟩ bits).1
  apply test_integral bz hv hp
  rcases h.2.2.2.2.2.2 with ⟨c,plus,minus⟩
  rcases hk with rfl|rfl|rfl
  · simpa using c
  · simpa using plus
  · simpa [sub_eq_add_neg] using minus

private theorem table_three :
    ∀ n : ZMod 3, IsSquare (2*(1+n^2)) → n.val ≠ 0 := by
  unfold IsSquare
  decide +kernel

private theorem table_five :
    ∀ n j : ZMod 25, j^2=0 → j≠0 → IsSquare (2*(1+n^2)) →
      IsSquare (2*(1+n^2)+8*j*n^2) → n.val%5=1 ∨ n.val%5=4 := by
  unfold IsSquare
  decide +kernel

theorem index_mod_three {a b : ℤ} (bz : b≠0) (ha : (a : ZMod 3)=0)
    (B : (ZMod 3)ˣ) (hb : (b : ZMod 3)=B) (bits : List Bool)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (hv : (ladder a b bits).1.2 ≠ 0)
    (hp : x^2=((ladder a b bits).1.1:ℚ)/(ladder a b bits).1.2) : index bits%3 ≠ 0 := by
  have H := full_lift_sieve bz (by simp [ha] : (a:ZMod 3)^2=0) B hb bits h hv hp 0 (Or.inl rfl)
  simp only [Int.cast_zero,zero_mul,add_zero] at H
  have hn := table_three (index bits) H
  rwa [ZMod.val_natCast] at hn

theorem index_mod_five {a b : ℤ} (bz : b≠0) (ha : (a : ZMod 25)^2=0)
    (nz : (a : ZMod 25)≠0) (B : (ZMod 25)ˣ) (hb : (b : ZMod 25)=B) (bits : List Bool)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (hv : (ladder a b bits).1.2 ≠ 0)
    (hp : x^2=((ladder a b bits).1.1:ℚ)/(ladder a b bits).1.2) :
    index bits%5=1 ∨ index bits%5=4 := by
  let j : ZMod 25 := (a:ZMod 25)*↑B⁻¹
  have hj : j^2=0 := by simp [j,mul_pow,ha]
  have nj : j≠0 := by
    intro hz
    have H := congrArg (·*(B:ZMod 25)) hz
    exact nz (by simpa [j,mul_assoc] using H)
  have f := full_lift_sieve bz ha B hb bits h hv hp
  have T := table_five (index bits) j hj nj (by simpa using f 0 (Or.inl rfl))
    (by simpa [j] using f 1 (Or.inr (Or.inl rfl)))
  rw [ZMod.val_natCast] at T
  omega

/-- All three local tests for every integer multiple of an actual unit-abscissa seed. -/
theorem group_sieve {a b : ℤ} (ha : 4∣a) (hb : Odd b)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (n : ℤ)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (atPoint : (n•P).xRep=![x^2,1])
    {m : ℕ} (ka : (a : ZMod m)^2=0) (B : (ZMod m)ˣ) (kb : (b : ZMod m)=B) :
    ∀ k : ℤ, k=0 ∨ k=1 ∨ k= -1 →
      IsSquare (2*(1+(n:ZMod m)^2)+(k:ZMod m)*8*((a:ZMod m)*↑B⁻¹)*(n:ZMod m)^2) := by
  have aux (j : ℕ) (atJ : (j•P).xRep=![x^2,1]) (k : ℤ) (hk : k=0 ∨ k=1 ∨ k= -1) :
      IsSquare (2*(1+(j:ZMod m)^2)+(k:ZMod m)*8*((a:ZMod m)*↑B⁻¹)*(j:ZMod m)^2) := by
    obtain ⟨c,nz,cx,cz⟩ := (ladder_group ha hb P seedX j.bits).1
    rw [index_bits,atJ] at cx cz
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at cx cz
    have finite : (ladder a b j.bits).1.2≠0 := by
      intro hz
      exact nz (by simpa [hz] using cz.symm)
    have value : x^2 = ((ladder a b j.bits).1.1:ℚ)/(ladder a b j.bits).1.2 := by
      rw [cx,cz]
      field_simp [nz]
    have bz : b≠0 := by obtain ⟨v,hv⟩ := hb; omega
    simpa only [index_bits] using full_lift_sieve bz ka B kb j.bits h finite value k hk
  intro k hk
  cases n with
  | ofNat j => simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using aux j (by simpa using atPoint) k hk
  | negSucc j =>
    have H := aux (j+1) (by simpa [negSucc_zsmul] using atPoint) k hk
    simpa only [Int.cast_negSucc, neg_sq] using H

#print axioms group_sieve

#print axioms index_mod_three
#print axioms index_mod_five

#print axioms ladder_scaled
#print axioms full_lift_sieve
end MagicSquareCoupledAbscissa.SeedOrbit
