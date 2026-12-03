import MagicSquareResearch.Circle3721Coordinates

/-! The two valuation layers at 71 on the twist ramified there. -/
namespace Circle3721
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩
private abbrev F := ZMod 71

def deepTerm (v : ZMod 71) (b c : ℕ) : Prop :=
  if 71∣c then IsSquare ((v+b)*((c/71:ℕ):ZMod 71)) else v+b=0

instance (v : ZMod 71) (b c : ℕ) : Decidable (deepTerm v b c) := by
  unfold deepTerm
  infer_instance

def ramified (k j l : ℕ) : Prop :=
  ((k:F)≠0 ∧ (j:F)≠0 ∧ (l:F)≠0 ∧ IsSquare ((k:F)*j) ∧ IsSquare ((k:F)*l)) ∨
    ∃ v : F, deepTerm v 0 k ∧ deepTerm v 1296 j ∧ deepTerm v 625 l

instance (k j l : ℕ) : Decidable (ramified k j l) := by unfold ramified; infer_instance

private theorem deep {M Q r : ℤ} {b c : ℕ} (qn : (Q:F)≠0)
    (E : 71*(M+b*Q^2)=c*r^2) : deepTerm ((M:F)/(Q:F)^2) b c := by
  unfold deepTerm
  by_cases h : 71∣c
  · rw [if_pos h]
    let a := c/71
    have ca : c=71*a := (Nat.mul_div_cancel' h).symm
    have A : M+b*Q^2=(a:ℤ)*r^2 := by rw [ca] at E; push_cast at E; nlinarith only [E]
    have A' := congrArg (fun z : ℤ => (z:F)) A
    push_cast at A'
    refine (isSquare_iff_exists_sq _).mpr ⟨(a:F)*r/Q,?_⟩
    change ((M:F)/Q^2+b)*(a:F)=_
    field_simp [qn]
    linear_combination (a:F)*A'
  · rw [if_neg h]
    have prime : Prime (71:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have div : (71:ℤ) ∣ (c:ℤ)*r^2 := E ▸ dvd_mul_right _ _
    have dr := prime.dvd_of_dvd_pow ((prime.dvd_mul.mp div).resolve_left (by exact_mod_cast h))
    obtain ⟨s,rfl⟩ := dr
    have A : M+b*Q^2=71*((c:ℤ)*s^2) := by nlinarith only [E]
    have A' := congrArg (fun z : ℤ => (z:F)) A
    push_cast at A'
    have zz : (71:F)=0 := by decide
    rw [zz,zero_mul] at A'
    field_simp [qn]
    linear_combination A'

theorem ramified_sieve {k j l : ℕ} (row : IntegralRow (-71) k j l) : ramified k j l := by
  obtain ⟨m,n,Q,R,S,T,cop,hn,hr,hs,ht⟩ := row
  subst n
  by_cases unit : (m:F)≠0
  · left
    have A := congrArg (fun z : ℤ => (z:F)) hr
    have B := congrArg (fun z : ℤ => (z:F)) hs
    have C := congrArg (fun z : ℤ => (z:F)) ht
    push_cast at A B C
    norm_num at B C
    rw [show (92016:F)=0 by decide,zero_mul,add_zero] at B
    rw [show (44375:F)=0 by decide,zero_mul,add_zero] at C
    have Rn : (R:F)≠0 := by intro z; exact unit (by rw [A,z]; ring)
    have kn : (k:F)≠0 := by intro z; exact unit (by rw [A,z]; ring)
    have jn : (j:F)≠0 := by intro z; exact unit (by rw [B,z]; ring)
    have ln : (l:F)≠0 := by intro z; exact unit (by rw [C,z]; ring)
    refine ⟨kn,jn,ln,(isSquare_iff_exists_sq _).mpr ⟨(j:F)*S/R,?_⟩,
      (isSquare_iff_exists_sq _).mpr ⟨(l:F)*T/R,?_⟩⟩
    · field_simp [Rn]
      linear_combination B-A
    · field_simp [Rn]
      linear_combination C-A
  · have zero := not_ne_iff.mp unit
    obtain ⟨M,hM⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 71).mp zero
    have qn : (Q:F)≠0 := by
      obtain ⟨i,j,H⟩ := cop
      have H' := congrArg (fun z : ℤ => (z:F)) H
      push_cast at H'
      intro z
      rw [zero,z] at H'
      norm_num at H'
    right
    refine ⟨(M:F)/Q^2,deep (r:=R) qn ?_,deep (r:=S) qn ?_,deep (r:=T) qn ?_⟩
    · rw [hM] at hr; linear_combination hr
    · rw [hM] at hs; linear_combination hs
    · rw [hM] at ht; linear_combination ht

end Circle3721
