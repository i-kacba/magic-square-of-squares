import MagicSquareResearch.DoubleDepthCornerDenominators

/-! Reduction of a signed 1112 phase relation at small split-prime multiplicity. -/
namespace MagicSquareCenter.DoubleDepthCorners

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations AllDepthTripleLight

private theorem length_mul {n m : ℕ} (N : n≠0) (M : m≠0) :
    (n*m).primeFactorsList.length=n.primeFactorsList.length+m.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul N M).length_eq

private theorem five_factor_shape {d p q : ℕ} (hd : 0<d) (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (dvd : p^2*q^2∣d) (three : 3≤d.primeFactors.card)
    (five : d.primeFactorsList.length≤5) :
    ∃ r, r.Prime ∧ p≠r ∧ q≠r ∧ d=p^2*q^2*r := by
  have third : ∃ r∈d.primeFactors, r≠p ∧ r≠q := by
    by_contra! h
    have sub : d.primeFactors⊆{p,q} := by
      intro r mem
      by_cases eq : r=p
      · simp [eq]
      · simp [h r mem eq]
    have le := Finset.card_le_card sub
    simp [pq] at le
    omega
  obtain ⟨r,mem,rp,rq⟩ := third
  obtain ⟨hr,rd,_⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨f,df⟩ := dvd
  have fn : f≠0 := by intro z; simp [df,z] at hd
  rw [df] at rd
  have rf : r∣f := (hr.dvd_mul.mp rd).resolve_left (by
    intro h
    rcases hr.dvd_mul.mp h with h|h
    · exact rp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))
    · exact rq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)))
  obtain ⟨c,fc⟩ := rf
  have cn : c≠0 := by intro z; simp [fc,z] at fn
  have root : d=p^2*q^2*(r*c) := by rw [df,fc]
  simp [root,length_mul,hp.ne_zero,hq.ne_zero,hr.ne_zero,cn,hp.primeFactorsList_pow,
    hq.primeFactorsList_pow,Nat.primeFactorsList_prime hr] at five
  have z : c.primeFactorsList=[] := List.length_eq_zero_iff.mp (by omega)
  have one := ((Nat.primeFactorsList_eq_nil c).mp z).resolve_left cn
  exact ⟨r,hr,rp.symm,rq.symm,by simpa [one] using root⟩

/-- Two even-depth rows and a third prime exhaust a budget of five split
prime occurrences. The resulting primitive root is observable through the lcm. -/
theorem five_factor_lcm_of_relation {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (normal : (fun j => (coefficient heavy sg j : ℚ)) ∈ torsionRelations w)
    (small : (splitPrimeFactors e).length≤5) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      cornerLCM (offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1))=(p^2*q^2*r)^2 := by
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,z,dp,prim,inj,square,norm,fits,equal,_,lcm,div⟩ :=
    primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  obtain ⟨k,dk⟩ := div
  have root : e=k*d := dk.trans (Nat.mul_comm d k)
  have kn : k≠0 := by intro zero; simp [root,zero] at he
  have split : splitPrimeFactors d=d.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro p mem
    obtain ⟨prime,dvd⟩ := (Nat.mem_primeFactorsList dp.ne').mp mem
    simpa using primitive_center_prime_mod_four prime dvd prim square
  have lengths := ((Nat.perm_primeFactorsList_mul kn dp.ne').filter (fun t : ℕ => decide (t%4=1))).length_eq
  change (splitPrimeFactors (k*d)).length=_ at lengths
  rw [←root,List.filter_append,List.length_append] at lengths
  change (splitPrimeFactors e).length=_+(splitPrimeFactors d).length at lengths
  rw [split] at lengths
  have smallD : d.primeFactorsList.length≤5 := by omega
  have three := (center_prime_support (show AdmissibleCenter d from ⟨u,v,dp,inj,square⟩)).1
  rw [split] at three
  have three' : 3≤d.primeFactors.card := by simpa [Nat.toFinset_factors] using three
  obtain ⟨π,idx,unit,N,B,U,F,sub,_⟩ := physical_word_phase_relations dp prim inj square z norm fits
  have cols (l) : |offset (columnWords π (fun i => d.factorization i) idx l)|=|directions u v l| := by
    rw [←abs_offset_unit_mul (U l),←F,fits]
  obtain ⟨p,q,diff,evenP,evenQ⟩ :=
    physical_two_even_primes dp prim inj square π idx N B cols heavy sg (sub (equal ▸ normal))
  have pFacts := Nat.mem_primeFactors.mp p.property
  have qFacts := Nat.mem_primeFactors.mp q.property
  have pq : (p:ℕ)≠(q:ℕ) := fun h => diff (Subtype.val_injective h)
  have square_dvd (i : d.primeFactors) (even : 2∣d.factorization i) : (i:ℕ)^2∣d := by
    apply ((Nat.mem_primeFactors.mp i.property).1.pow_dvd_iff_le_factorization dp.ne').mpr
    have h := BinaryDepthPhase.depth_pos dp i
    omega
  have dvd := (Nat.coprime_pow_primes 2 2 pFacts.1 qFacts.1 pq).mul_dvd_of_dvd_of_dvd
    (square_dvd p evenP) (square_dvd q evenQ)
  obtain ⟨r,hr,pr,qr,dval⟩ := five_factor_shape dp pFacts.1 qFacts.1 pq dvd three' smallD
  refine ⟨p,q,r,pFacts.1,qFacts.1,hr,pq,pr,qr,?_⟩
  exact lcm.trans (congrArg (fun n : ℕ => n^2) dval)

#print axioms five_factor_lcm_of_relation
end MagicSquareCenter.DoubleDepthCorners
