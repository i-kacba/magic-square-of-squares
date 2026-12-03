import MagicSquareResearch.TwoPrimeCenterCornerGrid
import MagicSquareResearch.TwoPrimeCenterBalancedEdge
import MagicSquareResearch.ThreePrimeCenterDivisors

/-! Primitive two-prime centers require both exponents to exceed one. -/
namespace TwoPrimeCenter

open ThreePrimeResidual

theorem exponents_at_least_two {p q k l : ℕ} {x y : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (hk : k≠0) (hl : l≠0)
    (S : Encoding p q k l x y) : 2≤k ∧ 2≤l := by
  obtain ⟨i,j,ne,iE,jE⟩ := exceptions S
  have iEdge := exception_is_edge hp hq pq hk S iE
  have jEdge := exception_is_edge hq hp pq.symm hl S.swap jE
  have not_q (balanced : S.qIndex j=l) : False :=
    balanced_edge_excluded hp hq hl S hk ne iE jE iEdge jEdge balanced
  have not_p (balanced : S.pIndex i=k) : False :=
    balanced_edge_excluded hq hp hk S.swap hl ne.symm jE iE jEdge iEdge balanced
  have a : k≠1 := by
    intro H
    apply not_p
    have le := S.pk i
    have nonzero : S.pIndex i≠0 := fun E => iE (Or.inl E)
    have nonfull : S.pIndex i≠2*k := fun E => iE (Or.inr E)
    omega
  have b : l≠1 := by
    intro H
    apply not_q
    have le := S.ql j
    have nonzero : S.qIndex j≠0 := fun E => jE (Or.inl E)
    have nonfull : S.qIndex j≠2*l := fun E => jE (Or.inr E)
    omega
  omega

end TwoPrimeCenter

namespace MagicSquareCenter

theorem primitive_two_prime_exponents {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (hk : k≠0) (hl : l≠0) (C : PrimitiveCenter (p^k*q^l)) : 2≤k ∧ 2≤l := by
  obtain ⟨x,y,_,hi,hs,pr⟩ := C
  obtain ⟨S⟩ := TwoPrimeCenter.encode_grid hp hq pq hk hl hi hs pr
  exact TwoPrimeCenter.exponents_at_least_two hp hq pq hk hl S

theorem primitive_center_ne_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q) :
    ¬PrimitiveCenter (p*q) := by
  intro C
  have H := primitive_two_prime_exponents hp hq pq (k:=1) (l:=1) (by decide) (by decide)
    (by simpa only [pow_one] using C)
  omega

theorem primitive_center_ne_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q) :
    ¬PrimitiveCenter (p^2*q) := by
  intro C
  have H := primitive_two_prime_exponents hp hq pq (k:=2) (l:=1) (by decide) (by decide)
    (by simpa only [pow_one] using C)
  omega

/-- After the two-prime exclusions, the sole smaller primitive candidate
under a prescribed p²qr center has root pqr. -/
theorem admissible_p2qr_requires_primitive_pqr {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (H : AdmissibleCenter (p^2*q*r)) : PrimitiveCenter (p*q*r) := by
  obtain ⟨d,M,C⟩ := admissible_p2qr_requires_smaller_center hp hq hr pq pr qr H
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at M
  rcases M with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (primitive_center_ne_pq hp hq pq C).elim
  · exact (primitive_center_ne_pq hp hr pr C).elim
  · exact (primitive_center_ne_pq hq hr qr C).elim
  · exact (primitive_center_ne_p2q hp hq pq C).elim
  · exact (primitive_center_ne_p2q hp hr pr C).elim
  · exact C

#print axioms admissible_p2qr_requires_primitive_pqr
#print axioms primitive_two_prime_exponents
#print axioms primitive_center_ne_pq
#print axioms primitive_center_ne_p2q
end MagicSquareCenter
