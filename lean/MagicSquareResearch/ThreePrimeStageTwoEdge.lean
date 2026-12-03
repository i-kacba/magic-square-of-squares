import MagicSquareResearch.ThreePrimeStageTwoQuotient

/-! Exceptional-edge bounds using the two actual corner decompositions. -/
namespace ThreePrimeResidual.StageTwo

open Audit AuditStageOne

private theorem not_dvd_pow_prod {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (m n : ℕ) : ¬(p:ℤ) ∣ (q:ℤ)^m*(r:ℤ)^n := by
  intro h
  have hd : p ∣ q^m*r^n := by exact_mod_cast h
  rcases hp.dvd_mul.mp hd with d|d
  · exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow d))
  · exact pr ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow d))

/-- Schwarz's edge comparison after subtracting the common corner exponents.
The variable exponents m,n record the *actual* oriented exponent differences. -/
theorem r_edge_quotient {name : String} {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (u v l k m n : ℕ) (sa sb : Bool) (different : 0 < m+n)
    (exception : namedWeights name 2 2=0 ∨ namedWeights name 2 3=0)
    (corners :
      let A := (star c)^2 * (a^u*(star a)^v) * (b^l*(star b)^k)
      let X := (side a sa)^m * (side b sb)^n
      let w := namedWord name a b c
      (w 0=A*X ∨ star (w 0)=A*X) ∧ (w 1=A*star X ∨ star (w 1)=A*star X))
    (layout : NamedLayout name a b c) : (r:ℤ)^4 < 2*(p:ℤ)^m*(q:ℤ)^n := by
  let A := (star c)^2 * (a^u*(star a)^v) * (b^l*(star b)^k)
  let a' := side a sa
  let b' := side b sb
  let X := a'^m*b'^n
  have na' : normZ a'=p := (side_norm _ _).trans na
  have nb' : normZ b'=q := (side_norm _ _).trans nb
  have N : normZ X=(p:ℤ)^m*(q:ℤ)^n := by rw [normZ_mul,normZ_pow,normZ_pow,na',nb']
  obtain ⟨R⟩ := component hr ro nc
  have ua := norm_units hr hp pr.symm na R.f
  have ub := norm_units hr hq qr.symm nb R.f
  have Aunit : IsUnit (R.f A) := by
    simpa [A] using ((R.other.pow 2).mul ((ua.1.pow u).mul (ua.2.pow v))).mul
      ((ub.1.pow l).mul (ub.2.pow k))
  have Akill : R.f (star A)^2=0 := by
    simp [A,star_mul,star_pow,map_mul,map_pow,mul_pow,R.kill]
  have zero {j : Fin 4} (h : namedWeights name 2 j=0) :
      diff R.f (namedWord name a b c j)=0 := by
    rw [namedWord,h]
    norm_num [factor,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,R.kill]
    <;> ring
  have Z : diff R.f (namedWord name a b c 2)=0 ∨ diff R.f (namedWord name a b c 3)=0 :=
    exception.elim (fun h => Or.inl (zero h)) (fun h => Or.inr (zero h))
  have axes : (X^2).re≠0 ∧ (X^2).im≠0 := by
    by_cases M : 0 < m
    · obtain ⟨P⟩ := component hp po na'
      have U := norm_units hp hq pq nb' P.f
      exact axes_of_factor hp P m M (by simpa only [star_pow,map_pow] using U.2.pow n)
    · have nn : 0 < n := by omega
      obtain ⟨Q⟩ := component hq qo nb'
      have U := norm_units hq hp pq.symm na' Q.f
      simpa only [X,mul_comm (a'^m) (b'^n)] using
        (axes_of_factor hq Q n nn (w:=a'^m) (by simpa only [star_pow,map_pow] using U.2.pow m))
  have B := edge_bound hr ro R.f layout corners.1 corners.2 Z Akill Aunit
    (N ▸ not_dvd_pow_prod hr hp hq pr.symm qr.symm m n) axes
  rw [N] at B
  nlinarith only [B]

#print axioms r_edge_quotient

end ThreePrimeResidual.StageTwo

