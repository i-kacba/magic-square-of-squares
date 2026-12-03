import MagicSquareResearch.CenterPrimeSupport
import MagicSquareResearch.FourPrimeSquarefreeSquare

/-! A four-factor center already gives a primitive board. -/
namespace MagicSquareCenter

theorem primitive_of_four_factors {e : ℕ} (four : e.primeFactorsList.length=4) {a b : ℤ}
    (he : 0<e) (I : (grid ((e:ℤ)^2) a b).Injective2)
    (S : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : Primitive (grid ((e:ℤ)^2) a b) := by
  intro p hp all
  obtain ⟨d,x,y,eq,pos,_,J,T,_⟩ := centered_divide_prime hp he I S all
  have lower := split_length_ge_four (show AdmissibleCenter d from ⟨x,y,pos,J,T⟩)
  have length : (splitPrimeFactors d).length≤d.primeFactorsList.length := List.length_filter_le _ _
  have E := (Nat.perm_primeFactorsList_mul hp.ne_zero pos.ne').length_eq
  rw [←eq,Nat.primeFactorsList_prime hp] at E
  simp at E
  omega

theorem not_admissible_large_four {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (pq : p≠q) (pr : p≠r) (ps : p≠s) (qr : q≠r) (qs : q≠s) (rs : r≠s)
    (res : p%8=5) (large : 2*(q*r*s)^2≤p^2) : ¬ AdmissibleCenter (p*q*r*s) := by
  rintro ⟨a,b,he,I,S⟩
  have length_mul {n m : ℕ} (N : n≠0) (M : m≠0) :
      (n*m).primeFactorsList.length = n.primeFactorsList.length + m.primeFactorsList.length := by
    simpa using (Nat.perm_primeFactorsList_mul N M).length_eq
  have four : (p*q*r*s).primeFactorsList.length=4 := by
    simp [length_mul,hp.ne_zero,hq.ne_zero,hr.ne_zero,hs.ne_zero,Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq,
      Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hs]
  exact ThreePrimeResidual.Physical.Binary.FourPrime.excluded_five_mod_eight (grid_lines _ _ _)
    (primitive_of_four_factors four he I S) I S hp hq hr hs pq pr ps qr qs rs res large rfl

#print axioms primitive_of_four_factors
#print axioms not_admissible_large_four
end MagicSquareCenter
