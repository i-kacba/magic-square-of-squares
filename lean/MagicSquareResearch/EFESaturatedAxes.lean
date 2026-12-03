import MagicSquareResearch.EFEFullPrime

/-! Neither axial factor of the saturated A and C determinants vanishes
on Gaussian generators of distinct odd prime norms. -/
namespace ThreePrimeResidual.EFESaturatedAxes

theorem no_conjugate_alignment {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r) :
    ¬PM ((a*c)^2) (star ((a*c)^2)) := by
  obtain ⟨P⟩ := component hp po na
  let : Fact (1 < p^2) := ⟨by have := hp.two_le; nlinarith⟩
  have zero : P.f ((a*c)^2)=0 := by simp [mul_pow,map_mul,map_pow,P.kill]
  have unit : IsUnit (P.f (star ((a*c)^2))) := by
    simpa [star_pow,star_mul,map_pow,map_mul] using
      (((norm_units hp hr pr nc P.f).2.mul P.other).pow 2)
  rintro (h|h)
  · exact unit.ne_zero ((congrArg P.f h).symm.trans zero)
  · exact unit.neg.ne_zero (by simpa only [map_neg] using (congrArg P.f h).symm.trans zero)

theorem coords_ne {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r) :
    ((a*c)^2).re≠0 ∧ ((a*c)^2).im≠0 := by
  have hh := no_conjugate_alignment hp hr pr po na nc
  generalize (a*c)^2=z at *
  constructor
  · intro h
    apply hh
    exact Or.inr (by ext <;> simp [h])
  · intro h
    apply hh
    exact Or.inl (by ext <;> simp [h])

#print axioms no_conjugate_alignment
#print axioms coords_ne
end ThreePrimeResidual.EFESaturatedAxes
