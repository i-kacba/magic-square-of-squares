import Mathlib.GroupTheory.IndexNSmul
import Mathlib.NumberTheory.Padics.RingHoms

/-! The doubling index in a group with a finite-index copy of the dyadic lattice. -/
namespace MagicSquareCenter.MixedDyadicIndex

noncomputable section

abbrev double (J : Type*) [AddCommGroup J] : J →+ J := nsmulAddMonoidHom 2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem index_double_z2 : (double ℤ_[2]).range.index = 2 := by
  let red : ℤ_[2] →+ ZMod 2 := PadicInt.toZMod.toAddMonoidHom
  have E : (double ℤ_[2]).range = red.ker := by
    ext x
    change (∃ y : ℤ_[2], 2 • y = x) ↔ red x = 0
    change (∃ y : ℤ_[2], 2 • y = x) ↔ PadicInt.toZMod x = 0
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    change (∃ y : ℤ_[2], 2 • y = x) ↔ (2 : ℤ_[2]) ∣ x
    simp only [two_nsmul, ← two_mul, dvd_def, eq_comm]
  have surj : Function.Surjective red := ZMod.ringHom_surjective PadicInt.toZMod
  rw [E, AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective red surj]
  simp

private theorem index_double_lattice :
    (double (ℤ_[2] × ℤ_[2])).range.index = 4 := by
  have E : (double (ℤ_[2] × ℤ_[2])).range =
      (double ℤ_[2]).range.prod (double ℤ_[2]).range := by
    ext x
    change (∃ y : ℤ_[2] × ℤ_[2], 2 • y = x) ↔
      (∃ a : ℤ_[2], 2 • a = x.1) ∧ (∃ b : ℤ_[2], 2 • b = x.2)
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a,b), Prod.ext ha hb⟩
  rw [E, AddSubgroup.index_prod, index_double_z2]

private theorem double_lattice_injective :
    Function.Injective (double (ℤ_[2] × ℤ_[2])) := by
  intro x y h
  have cancel {a b : ℤ_[2]} (eq : 2 • a = 2 • b) : a = b := by
    rw [two_nsmul, two_nsmul, ← two_mul, ← two_mul] at eq
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ_[2]) ≠ 0) eq
  exact Prod.ext (cancel (congrArg Prod.fst h)) (cancel (congrArg Prod.snd h))

/-- The factor 4 comes from reduction of the lattice modulo 2. The remaining
factor is the actual kernel of doubling on the ambient group. -/
theorem doubling_index {J : Type*} [AddCommGroup J] (H : AddSubgroup J) [H.FiniteIndex]
    (e : H ≃+ ℤ_[2] × ℤ_[2]) :
    (double J).range.index = 4 * Nat.card (double J).ker ∧
      (double J).range.index ≠ 0 := by
  let d := double J
  let k := d.ker
  have idxH : (double H).range.index = 4 := by
    calc
      _ = (double (ℤ_[2] × ℤ_[2])).range.index := by
        simpa [double, AddEquiv.map_range_nsmulAddMonoidHom] using
          (AddSubgroup.index_map_equiv (double H).range e).symm
      _ = 4 := index_double_lattice
  have mapSubtype : (double H).range.map H.subtype = H.map d := by
    ext x
    constructor
    · rintro ⟨_, ⟨y,rfl⟩,rfl⟩
      exact ⟨y,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨double H ⟨y,hy⟩,⟨⟨y,hy⟩,rfl⟩,rfl⟩
  have disjoint : H ⊓ k = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hz : double H ⟨x,hx.1⟩ = 0 := Subtype.ext (AddMonoidHom.mem_ker.mp hx.2)
    have he : double (ℤ_[2] × ℤ_[2]) (e ⟨x,hx.1⟩) =
        double (ℤ_[2] × ℤ_[2]) (e 0) := by
      change 2 • e ⟨x,hx.1⟩ = 2 • e 0
      rw [← map_nsmul, ← map_nsmul]
      change e (double H ⟨x,hx.1⟩) = e (double H 0)
      simp [hz]
    exact e.injective (double_lattice_injective he) |> congrArg Subtype.val
  have rel : H.relIndex (H ⊔ k) = Nat.card k := by
    rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right, disjoint,
      AddSubgroup.relIndex_bot_left]
  have hidx : Nat.card k * (H ⊔ k).index = H.index := by
    rw [← rel, AddSubgroup.relIndex_mul_index le_sup_left]
  have finiteH : H.index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have nonzero : (H ⊔ k).index ≠ 0 := by
    intro hz
    exact finiteH (by rw [← hidx, hz, mul_zero])
  have eq : (H ⊔ k).index * d.range.index = 4 * (Nat.card k * (H ⊔ k).index) := by
    calc
      _ = (H.map d).index := (H.index_map d).symm
      _ = 4 * H.index := by rw [← mapSubtype, AddSubgroup.index_map_subtype, idxH]
      _ = _ := by rw [hidx]
  have result : d.range.index = 4 * Nat.card k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nonzero)
    simpa only [mul_left_comm, mul_comm, mul_assoc] using eq
  refine ⟨result,?_⟩
  intro hz
  change d.range.index = 0 at hz
  rw [result] at hz
  have z : Nat.card k = 0 := by omega
  exact finiteH (by rw [← hidx, z, zero_mul])

#print axioms doubling_index

end
end MagicSquareCenter.MixedDyadicIndex

