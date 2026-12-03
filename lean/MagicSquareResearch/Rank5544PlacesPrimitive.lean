import MagicSquareResearch.Rank5544PlacesChart

/-! Primitive residue charts and the real Hilbert factor for A and AB. -/

namespace MagicSquareRank5544.Translated
open MagicSquareCorner5544
open MagicSquareRank5544

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem ramified {p : ℕ} (hp : p.Prime) {A B C t u v : ℤ}
    (unit : (A:ZMod p)≠0) (eq : (p:ℤ)*A*t^2=B*u^2+C*v^2)
    (hu : (u:ZMod p)=0) (hv : (v:ZMod p)=0) : (t:ZMod p)=0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,ei⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu
  obtain ⟨j,ej⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv
  rw [ei,ej] at eq
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have ee : A*t^2=(p:ℤ)*(B*i^2+C*j^2) := by
    apply mul_left_cancel₀ pn
    linear_combination eq
  have red := congrArg (fun n : ℤ => (n:ZMod p)) ee
  simpa [unit] using red

theorem primitive_five {ab t z} (h : Chart ab t z) : (t:ZMod 5)≠0 := by
  intro ht
  have hz := (pair_primitive h (by decide : Nat.Prime 5)).resolve_left (by simpa using ht)
  have he := h.equal 0 1
  have zr : root 0=0 := by decide
  simp only [zr,zero_mul,add_zero] at he
  have unit := (by decide +kernel : ∀ b, (delta b 1:ZMod 5)≠0) ab
  have dz := (by decide +kernel : ∀ b, (delta b 0:ZMod 5)=0) ab
  have red := congrArg (fun n : ℤ => (n:ZMod 5)) he
  push_cast at red
  have z1 : (z 1:ZMod 5)=0 := by simpa [ht,unit,dz] using red.symm
  have de := (by decide +kernel : ∀ b, 5*(delta b 0/5)=delta b 0) ab
  exact hz (ramified (by decide : Nat.Prime 5)
    ((by decide +kernel : ∀ b, ((delta b 0/5:ℤ):ZMod 5)≠0) ab)
    (show (5:ℤ)*(delta ab 0/5)*z 0^2 = delta ab 1*z 1^2+root 1*t^2 by rwa [de]) z1 ht)

theorem primitive_seven {ab t z} (h : Chart ab t z) : (z 0:ZMod 7)≠0 := by
  intro hz
  have ht := (pair_primitive h (by decide : Nat.Prime 7)).resolve_right (by simpa using hz)
  have he := h.equal 0 1
  have zr : root 0=0 := by decide
  simp only [zr,zero_mul,add_zero] at he
  have d1 := (by decide +kernel : ∀ b, (delta b 1:ZMod 7)≠0) ab
  have dr : (root 1:ZMod 7)=0 := by decide +kernel
  have red := congrArg (fun n : ℤ => (n:ZMod 7)) he
  push_cast at red
  have z1 : (z 1:ZMod 7)=0 := by simpa [hz,d1,dr] using red.symm
  apply ht
  apply ramified (by decide : Nat.Prime 7) (A:=root 1/7)
    (by decide +kernel) (u:=z 0) (v:=z 1) (B:=delta ab 0) (C:= -delta ab 1) _ hz z1
  rw [show ((7:ℕ):ℤ)*(root 1/7)=root 1 by decide +kernel]
  linear_combination -he

theorem primitive_eleven {ab t z} (h : Chart ab t z) : (t:ZMod 11)≠0 := by
  apply (primitive_pair (by decide : Nat.Prime 11) h.cop).resolve_right
  push_cast
  simp [show (11:ZMod 11)=0 by decide]

private theorem polar_sign {c u v : Fin 3 → ℤ}
    (bc : 0 < c 1*c 2) (P : quad c u=0) (Q : quad c v=0) (ne : polar c u v≠0) :
    0 < polar c u v*(c 0*u 0*v 0) := by
  let L := polar c u v
  have eq : L*(L-2*(c 0*u 0*v 0)) = -(c 1*c 2)*(u 1*v 2-u 2*v 1)^2 := by
    dsimp [L,polar]
    unfold quad at P Q
    linear_combination (c 1*v 1^2+c 2*v 2^2)*P-c 0*u 0^2*Q
  change L≠0 at ne
  change 0<L*_
  have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bc.le) (sq_nonneg (u 1*v 2-u 2*v 1))
  nlinarith only [eq,h,sq_pos_of_ne_zero ne]

theorem real_sign {ab t z} (h : Chart ab t z) :
    0 < L ab t z 1 * L ab t z 2 := by
  have hh (i : Fin 3) (bc : 0<C ab i 1*C ab i 2) :
      0<L ab t z i*(C ab i 0*U ab i 0*t) :=
    polar_sign bc (fixed ab i).1 (conic h i) (tangent_ne h i)
  have s1 := hh 1 ((by decide +kernel : ∀ b, 0<C b 1 1*C b 1 2) ab)
  have s2 := hh 2 ((by decide +kernel : ∀ b, 0<C b 2 1*C b 2 2) ab)
  have cs := (by decide +kernel : ∀ b, 0<(C b 1 0*U b 1 0)*(C b 2 0*U b 2 0)) ab
  have pos := mul_pos cs (sq_pos_of_ne_zero h.nonzero)
  apply pos_of_mul_pos_left (b:=(C ab 1 0*U ab 1 0)*(C ab 2 0*U ab 2 0)*t^2) _ pos.le
  convert mul_pos s1 s2 using 1 <;> ring

#print axioms primitive_five
#print axioms primitive_seven
#print axioms primitive_eleven
#print axioms real_sign
end MagicSquareRank5544.Translated

