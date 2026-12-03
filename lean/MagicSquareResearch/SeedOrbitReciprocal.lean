import MagicSquareResearch.SeedOrbitPrimePowers

/-! Inverting the slope exchanges the abscissa numerator and denominator at
odd indices. This gives the local center and corner tests at primes of either leg. -/
namespace MagicSquareCoupledAbscissa.SeedOrbit

private def Swapped (p q : Coord) : Prop :=
  ∃ k : ℚ, k≠0 ∧ (q.1:ℚ)=k*p.2 ∧ (q.2:ℚ)=k*p.1

private def Rescaled (a b : ℤ) (p q : Coord) : Prop :=
  ∃ k : ℚ, k≠0 ∧ (q.1:ℚ)=k*b^2*p.1 ∧ (q.2:ℚ)=k*a^2*p.2

private theorem double_scaled {a b : ℤ} (ha : (a:ℚ)≠0) (hb : (b:ℚ)≠0) {p q : Coord}
    (h : Rescaled a b p q) : Rescaled a b (double a b p) (double b a q) := by
  obtain ⟨k,hk,hx,hv⟩ := h
  refine ⟨k^4*a^4*b^2,by positivity,?_,?_⟩ <;> dsimp only [double] <;> push_cast <;>
    rw [hx,hv] <;> ring

private theorem double_swapped {a b : ℤ} (hb : (b:ℚ)≠0) {p q : Coord}
    (h : Swapped p q) : Rescaled a b (double a b p) (double b a q) := by
  obtain ⟨k,hk,hx,hv⟩ := h
  refine ⟨k^4/b^2,by positivity,?_,?_⟩ <;> dsimp only [double] <;> push_cast <;>
    rw [hx,hv] <;> field_simp [hb] <;> ring

private theorem add_mixed {a b : ℤ} (ha : (a:ℚ)≠0) {p q u v : Coord}
    (h : Rescaled a b p q) (j : Swapped u v) :
    Swapped (addAdjacent a b p u) (addAdjacent b a q v) := by
  obtain ⟨k,hk,hx,hv⟩ := h
  obtain ⟨l,hl,jx,jv⟩ := j
  refine ⟨a^4*k^2*l^2,by positivity,?_,?_⟩ <;> dsimp only [addAdjacent] <;>
    push_cast <;> rw [hx,hv,jx,jv] <;> ring

private theorem add_symm (a b : ℤ) (p q : Coord) : addAdjacent a b p q=addAdjacent a b q p := by
  apply Prod.ext <;> dsimp [addAdjacent] <;> ring

private theorem ladder_swap {a b : ℤ} (ha : (a:ℚ)≠0) (hb : (b:ℚ)≠0) (bits : List Bool) :
    let (p,u) := ladder a b bits
    let (q,v) := ladder b a bits
    if index bits%2=0 then Rescaled a b p q ∧ Swapped u v
    else Swapped p q ∧ Rescaled a b u v := by
  induction bits with
  | nil =>
    simp only [ladder,index,Nat.zero_mod,if_true]
    exact ⟨⟨1/(b:ℚ)^2,by positivity,by dsimp; field_simp,by simp⟩,
      ⟨1,by norm_num,by simp,by simp⟩⟩
  | cons bit bits ih =>
    dsimp only at ih
    by_cases h : index bits%2=0
    · rw [if_pos h] at ih
      have mid := add_mixed ha ih.1 ih.2
      cases bit
      · simpa [ladder,index,Nat.mul_mod] using And.intro (double_scaled ha hb ih.1) mid
      · simpa [ladder,index,Nat.mul_mod] using And.intro mid (double_swapped hb ih.2)
    · rw [if_neg h] at ih
      have mid := add_mixed ha ih.2 ih.1
      rw [add_symm a b (ladder a b bits).2,add_symm b a (ladder b a bits).2] at mid
      cases bit
      · simpa [ladder,index,Nat.mul_mod] using And.intro (double_swapped hb ih.1) mid
      · simpa [ladder,index,Nat.mul_mod] using And.intro mid (double_scaled ha hb ih.2)

private theorem conditions_inv {x z : ℚ} (h : Conditions x z) : Conditions x⁻¹ z⁻¹ := by
  obtain ⟨hx,hz,hr,hd,s,t,c,p,q⟩ := h
  have E : center x⁻¹ z⁻¹ = center x z/(x^2*z)^2 := by
    unfold center
    field_simp; ring
  have F : 8*(x⁻¹)^2*z⁻¹=(8*x^2*z)/(x^2*z)^2 := by field_simp
  refine ⟨inv_ne_zero hx,inv_ne_zero hz,?_,?_,?_,?_,?_,?_,?_⟩
  · intro E
    apply hr
    have H := congrArg (fun w : ℚ => w⁻¹) E
    simpa only [inv_pow,inv_inv,inv_one] using H
  · intro E
    apply hd
    have H := congrArg (fun w : ℚ => w⁻¹) E
    simpa only [inv_pow,inv_inv] using H
  · have eq : z⁻¹^2+1=(z^2+1)/z^2 := by field_simp; ring
    rw [eq]; exact s.div (IsSquare.sq _)
  · have eq : z⁻¹^2+x⁻¹^4=(z^2+x^4)/(x^2*z)^2 := by field_simp; ring
    rw [eq]; exact t.div (IsSquare.sq _)
  · rw [E]; exact c.div (IsSquare.sq _)
  · rw [E,F,←add_div]; exact p.div (IsSquare.sq _)
  · rw [E,F,←sub_div]; exact q.div (IsSquare.sq _)

theorem reciprocal_tests {x z : ℚ} : Conditions x z ↔ Conditions x⁻¹ z⁻¹ :=
  ⟨conditions_inv, fun h => by simpa using conditions_inv h⟩

private theorem inverted_lift {a b : ℤ} (ha : 4∣a) (hb : Odd b) (bits : List Bool)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (hv : (ladder a b bits).1.2≠0)
    (hp : x^2=((ladder a b bits).1.1:ℚ)/(ladder a b bits).1.2) :
    (ladder b a bits).1.2≠0 ∧
    (x⁻¹)^2=((ladder b a bits).1.1:ℚ)/(ladder b a bits).1.2 := by
  have az : (a:ℚ)≠0 := by intro H; exact h.2.1 (by simp [H])
  have bz : (b:ℚ)≠0 := by intro H; exact h.2.1 (by simp [H])
  have N := full_lift_index ha hb bits h hv hp
  have odd : ¬index bits%2=0 := by omega
  have L := ladder_swap az bz bits
  dsimp only at L
  rw [if_neg odd] at L
  obtain ⟨k,hk,eq1,eq2⟩ := L.1
  have nz : ((ladder a b bits).1.1:ℚ)≠0 := by
    intro hz
    exact (pow_ne_zero 2 h.1) (by simpa [hz] using hp)
  constructor
  · intro H
    exact mul_ne_zero hk nz (by simpa [H] using eq2.symm)
  · rw [eq1,eq2,inv_pow,hp,inv_div]
    field_simp

theorem denominator_sieve {a b : ℤ} (ha : 4∣a) (hb : Odd b) (bits : List Bool)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (hv : (ladder a b bits).1.2≠0)
    (hp : x^2=((ladder a b bits).1.1:ℚ)/(ladder a b bits).1.2)
    {m : ℕ} (kb : (b:ZMod m)^2=0) (A : (ZMod m)ˣ) (ka : (a:ZMod m)=A) :
    ∀ k : ℤ, k=0 ∨ k=1 ∨ k= -1 →
      IsSquare (2*(1+(index bits:ZMod m)^2)+(k:ZMod m)*8*((b:ZMod m)*↑A⁻¹)*(index bits)^2) := by
  have az : a≠0 := by intro H; exact h.2.1 (by simp [H])
  have r : Conditions x⁻¹ ((b:ℚ)/a) := by simpa only [inv_div] using conditions_inv h
  have L := inverted_lift ha hb bits h hv hp
  exact full_lift_sieve az kb A ka bits r L.1 L.2

#print axioms reciprocal_tests
#print axioms denominator_sieve
end MagicSquareCoupledAbscissa.SeedOrbit
