import MagicSquareResearch.ThreePrimeCenterExclusion
import MagicSquareResearch.Balance

/-! Primitive normalization inside the divisors of a prescribed center root. -/
namespace MagicSquareCenter

def PrimitiveCenter (e : ℕ) : Prop := ∃ a b : ℤ, 0<e ∧
    (grid ((e:ℤ)^2) a b).Injective2 ∧ (∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) ∧
    Primitive (grid ((e:ℤ)^2) a b)

theorem primitive_divisor {e : ℕ} (H : AdmissibleCenter e) : ∃ d, d∣e ∧ PrimitiveCenter d := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    obtain ⟨a,b,pos,inj,sq⟩ := H
    by_cases P : Primitive (grid ((e:ℤ)^2) a b)
    · exact ⟨e,dvd_refl _,a,b,pos,inj,sq,P⟩
    · unfold Primitive at P; push_neg at P
      obtain ⟨p,hp,all⟩ := P
      obtain ⟨u,x,y,E,U,sm,I,S,_⟩ := centered_divide_prime hp pos inj sq all
      obtain ⟨d,D,h⟩ := ih u sm ⟨x,y,U,I,S⟩
      exact ⟨d,D.trans (E ▸ dvd_mul_left u p),h⟩

theorem primitive_center_ne_one : ¬ PrimitiveCenter 1 := by
  rintro ⟨a,b,_,I,S,_⟩
  have lo := (S 0 0).1
  have hi := (S 2 2).1
  simp [grid] at lo hi
  have A : a=0 := by omega
  have h := (I (show grid ((1:ℤ)^2) a b 0 0=grid ((1:ℤ)^2) a b 1 1 by simp [grid,A])).1
  contradiction

theorem primitive_center_not_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0<k) :
    ¬ PrimitiveCenter (p^k) := by
  rintro ⟨a,b,pos,I,S,P⟩
  have h := primitive_prime_power_balance pos hp hk (by simp : p^k=p^k*1) I S P
  have l := one_lt_pow₀ hp.one_lt hk.ne'
  norm_num at h
  nlinarith

private theorem divisor_shapes {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (dvd : d∣p^2*q*r) : d∈[1,p,q,r,p^2,p*q,p*r,q*r,p^2*q,p^2*r,p*q*r,p^2*q*r] := by
  rw [pow_two] at dvd
  obtain ⟨u,z,U,Z,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨v,y,V,Y,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul U
  obtain ⟨w,x,W,X,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul V
  rcases (Nat.dvd_prime hp).mp W with rfl|rfl <;> rcases (Nat.dvd_prime hp).mp X with rfl|rfl <;>
    rcases (Nat.dvd_prime hq).mp Y with rfl|rfl <;> rcases (Nat.dvd_prime hr).mp Z with rfl|rfl <;>
    simp [pow_two]

theorem admissible_p2qr_requires_smaller_center {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (H : AdmissibleCenter (p^2*q*r)) :
    ∃ d∈[p*q,p*r,q*r,p^2*q,p^2*r,p*q*r], PrimitiveCenter d := by
  obtain ⟨d,D,C⟩ := primitive_divisor H
  have K := divisor_shapes hp hq hr D
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at K ⊢
  have not_prime {n : ℕ} (pn : n.Prime) : ¬PrimitiveCenter n := by
    simpa using primitive_center_not_prime_power pn (by decide : 0<1)
  rcases K with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst d
  · exact (primitive_center_ne_one C).elim
  · exact (not_prime hp C).elim
  · exact (not_prime hq C).elim
  · exact (not_prime hr C).elim
  · exact (primitive_center_not_prime_power hp (by decide : 0<2) C).elim
  · exact ⟨p*q,by simp,C⟩
  · exact ⟨p*r,by simp,C⟩
  · exact ⟨q*r,by simp,C⟩
  · exact ⟨p^2*q,by simp,C⟩
  · exact ⟨p^2*r,by simp,C⟩
  · exact ⟨p*q*r,by simp,C⟩
  · obtain ⟨a,b,_,I,S,P⟩ := C
    exact (primitive_center_ne_p2qr (grid_lines _ _ _) P I S rfl hp hq hr pq pr qr rfl).elim

#print axioms primitive_divisor
#print axioms admissible_p2qr_requires_smaller_center
end MagicSquareCenter
