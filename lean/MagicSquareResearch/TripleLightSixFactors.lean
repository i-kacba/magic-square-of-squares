import MagicSquareResearch.TripleLightDenominatorRows

/-! Exact prime multiplicities at the first possible length for a signed 1112 relation. -/
namespace MagicSquareCenter.TripleLightDenominators
open ThreePrimeResidual PhaseRelations OffsetProductOverlap AllDepthTripleLight

private theorem length_mul {n m : ℕ} (N : n≠0) (M : m≠0) :
    (n*m).primeFactorsList.length=n.primeFactorsList.length+m.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul N M).length_eq

private theorem six_factor_shape {d p q : ℕ} (hd : 0<d) (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (dvd : p^2*q^2∣d) (three : 3≤d.primeFactors.card)
    (evenP : 2∣d.factorization p) (evenQ : 2∣d.factorization q)
    (six : d.primeFactorsList.length=6) :
    ∃ r s, r.Prime ∧ s.Prime ∧ p≠r ∧ q≠r ∧ p≠s ∧ q≠s ∧ d=p^2*q^2*r*s := by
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
    hq.primeFactorsList_pow,Nat.primeFactorsList_prime hr] at six
  obtain ⟨s,S⟩ := List.length_eq_one_iff.mp (show c.primeFactorsList.length=1 by omega)
  have hs : s.Prime := Nat.prime_of_mem_primeFactorsList (n:=c) (by simp [S])
  have cs : c=s := by simpa [S] using (Nat.prod_primeFactorsList cn).symm
  have ds : d=p^2*q^2*r*s := by rw [root,cs]; ring
  have ex (t : ℕ) : d.factorization t =
      (if t=p then 2 else 0)+(if t=q then 2 else 0)+(if t=r then 1 else 0)+(if s=t then 1 else 0) := by
    rw [ds,Nat.factorization_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hr.ne_zero) hs.ne_zero,Finsupp.add_apply,
      three_prime_depths rfl hp hq hr,hs.factorization,Finsupp.single_apply]
  have ps : p≠s := by
    rintro rfl
    simp [ex,pq,rp.symm] at evenP
  have qs : q≠s := by
    rintro rfl
    simp [ex,pq.symm,rq.symm] at evenQ
  exact ⟨r,s,hr,hs,rp.symm,rq.symm,ps,qs,ds⟩

/-- At primitive length six the paired primes both have exact depth two
in the primitive root and in the exceptional denominator. The two remaining
occurrences may coincide with each other only. -/
theorem six_factor_denominators {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    let d := (cornerLCM D).sqrt
    d.primeFactorsList.length=6 →
      ∃ p q r t : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ t.Prime ∧
        p≠q ∧ p≠r ∧ q≠r ∧ p≠t ∧ q≠t ∧ d=p^2*q^2*r*t ∧
        (D h).factorization p=2 ∧ (D h).factorization q=2 ∧
        (∀ l, l≠h → (D l).factorization p=4 ∧ (D l).factorization q=4) ∧
        (D h=(p*q*r*t)^2 ∨ (r=t ∧ D h=(p*q*r)^2)) := by
  intro D
  dsimp only
  intro six
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,z,dp,prim,inj,square,norm,fits,equal,den,lcm,_⟩ :=
    DoubleDepthCorners.primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  change D=offsetDens d u v at den
  change cornerLCM D=d^2 at lcm
  change (cornerLCM D).sqrt.primeFactorsList.length=6 at six
  rw [lcm,Nat.sqrt_eq'] at six ⊢
  obtain ⟨tag,half,light,⟨p,q,P,Q,tags⟩,even,rows⟩ :=
    physical_denominator_rows dp prim inj square z norm fits h sg (equal ▸ rel)
  have split : splitPrimeFactors d=d.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro t mem
    obtain ⟨prime,dvd⟩ := (Nat.mem_primeFactorsList dp.ne').mp mem
    simpa using primitive_center_prime_mod_four prime dvd prim square
  have three := (center_prime_support (show AdmissibleCenter d from ⟨u,v,dp,inj,square⟩)).1
  rw [split] at three
  have card : 3≤d.primeFactors.card := by simpa [Nat.toFinset_factors] using three
  have hp := (Nat.mem_primeFactors.mp p.property).1
  have hq := (Nat.mem_primeFactors.mp q.property).1
  have pq : (p:ℕ)≠(q:ℕ) := fun eq => tags (congrArg tag (Subtype.val_injective eq))
  have square_dvd (i : d.primeFactors) (H : half i=true) : (i:ℕ)^2∣d := by
    apply ((Nat.mem_primeFactors.mp i.property).1.pow_dvd_iff_le_factorization dp.ne').mpr
    have eq := even i H
    have pos := BinaryDepthPhase.depth_pos dp i
    omega
  have both := (Nat.coprime_pow_primes 2 2 hp hq pq).mul_dvd_of_dvd_of_dvd (square_dvd p P) (square_dvd q Q)
  obtain ⟨r,t,hr,ht,pr,qr,pt,qt,root⟩ := six_factor_shape dp hp hq pq both card (even p P) (even q Q) six
  have ex (x : ℕ) : d.factorization x =
      (if x=p.val then 2 else 0)+(if x=q.val then 2 else 0)+(if x=r then 1 else 0)+(if t=x then 1 else 0) := by
    rw [congrArg (fun n : ℕ => n.factorization x) root,Nat.factorization_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hr.ne_zero) ht.ne_zero,Finsupp.add_apply,
      three_prime_depths rfl hp hq hr,ht.factorization,Finsupp.single_apply]
  have atP (j) : (D j).factorization p=if j=h then 2 else 4 := by
    rw [den,rows p j]
    simp [P,ex,pq,pr,pt.symm]
  have atQ (j) : (D j).factorization q=if j=h then 2 else 4 := by
    rw [den,rows q j]
    simp [Q,ex,pq.symm,qr,qt.symm]
  refine ⟨p,q,r,t,hp,hq,hr,ht,pq,pr,qr,pt,qt,root,by simpa using atP h,by simpa using atQ h,
    fun j ne => ⟨by simpa [ne] using atP j,by simpa [ne] using atQ j⟩,?_⟩
  have rest (i : d.primeFactors) :
      (D h).factorization i=if half i then d.factorization i else 2*d.factorization i := by
    rw [den,rows i h]
    cases half i <;> simp [Ne.symm (light i)]
  have full (x : ℕ) (X : d.factorization x=1) : (D h).factorization x=2 := by
    have xm : x∈d.primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,X]; decide
    let i : d.primeFactors := ⟨x,xm⟩
    have no : half i=false := by
      cases H : half i
      · rfl
      · have bad := even i H
        change 2∣d.factorization x at bad
        simp [X] at bad
    simpa [i,no,X] using rest i
  have off (x : ℕ) (X : d.factorization x=0) : (D h).factorization x=0 := by
    rw [den]
    apply denominator_supported dp
    simp [←Nat.support_factorization,Finsupp.mem_support_iff,X]
  have dn : D h≠0 := (Rat.den_pos _).ne'
  have triple : p.val*q.val*r≠0 := mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have values (x : ℕ) : ((p.val*q.val*r*t)^2).factorization x =
      2*((if x=p.val then 1 else 0)+(if x=q.val then 1 else 0)+(if x=r then 1 else 0)+(if t=x then 1 else 0)) := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_mul triple ht.ne_zero,
      Finsupp.add_apply,three_prime_depths (show p.val*q.val*r=p.val^1*q.val^1*r by simp) hp hq hr,
      ht.factorization,Finsupp.single_apply]
  by_cases rt : r=t
  · subst t
    have rm : r∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,by rw [root]; exact dvd_mul_left _ _,dp.ne'⟩
    let i : d.primeFactors := ⟨r,rm⟩
    have R : (D h).factorization r=2 ∨ (D h).factorization r=4 := by
      have hh := rest i
      change (D h).factorization r=(if half i then d.factorization r else 2*d.factorization r) at hh
      cases H : half i <;> simp [H,ex,pr.symm,qr.symm] at hh <;> omega
    rcases R with R|R
    · right
      refine ⟨rfl, Nat.factorization_inj dn (pow_ne_zero 2 triple) ?_⟩
      ext x
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
        three_prime_depths (show p.val*q.val*r=p.val^1*q.val^1*r by simp) hp hq hr]
      by_cases xp : x=p.val
      · simpa [xp,pq,pr] using atP h
      by_cases xq : x=q.val
      · simpa [xq,pq.symm,qr] using atQ h
      by_cases xr : x=r
      · simpa [xr,xp,xq,pr.symm,qr.symm] using R
      simp [xp,xq,xr,off x (by simp [ex,xp,xq,xr,(Ne.symm xr)])]
    · left
      apply Nat.factorization_inj dn (pow_ne_zero 2 (mul_ne_zero triple ht.ne_zero))
      ext x
      rw [values]
      by_cases xp : x=p.val
      · simpa [xp,pq,pr,pr.symm] using atP h
      by_cases xq : x=q.val
      · simpa [xq,pq.symm,qr,qr.symm] using atQ h
      by_cases xr : x=r
      · simpa [xr,pr.symm,qr.symm] using R
      simp [xp,xq,xr,Ne.symm xr,off x (by simp [ex,xp,xq,xr,Ne.symm xr])]
  · left
    apply Nat.factorization_inj dn (pow_ne_zero 2 (mul_ne_zero triple ht.ne_zero))
    ext x
    rw [values]
    by_cases xp : x=p.val
    · simpa [xp,pq,pr,pt.symm] using atP h
    by_cases xq : x=q.val
    · simpa [xq,pq.symm,qr,qt.symm] using atQ h
    by_cases xr : x=r
    · simpa [xr,pr.symm,qr.symm,(Ne.symm rt)] using full r (by simp [ex,pr.symm,qr.symm,(Ne.symm rt)])
    by_cases xt : x=t
    · simpa [xt,pt.symm,qt.symm,(Ne.symm rt)] using full t (by simp [ex,pt.symm,qt.symm,(Ne.symm rt)])
    simp [xp,xq,xr,Ne.symm xt,off x (by simp [ex,xp,xq,xr,Ne.symm xt])]

/-- When the original center root contains at most six split-prime
occurrences, removing the common scale removes no split prime. -/
theorem six_split_in_original_scale {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    (splitPrimeFactors e).length≤6 →
    let d := (cornerLCM (offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1))).sqrt
    d.primeFactorsList.length=6 ∧ ∃ k, e=k*d ∧ splitPrimeFactors k=[] := by
  intro small root
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,_,dp,prim,_,square,_,_,_,_,lcm,div⟩ :=
    DoubleDepthCorners.primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  have E : root=d := by dsimp only [root]; rw [lcm,Nat.sqrt_eq']
  rw [E]
  obtain ⟨k,dk⟩ := div
  have scale : e=k*d := dk.trans (Nat.mul_comm d k)
  have kn : k≠0 := by intro z; simp [scale,z] at he
  have split : splitPrimeFactors d=d.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro p mem
    obtain ⟨hp,dvd⟩ := (Nat.mem_primeFactorsList dp.ne').mp mem
    simpa using primitive_center_prime_mod_four hp dvd prim square
  have six := DoubleDepthCorners.six_factors_in_primitive_root lines center distinct sq w wn fit h sg rel
  rw [lcm,Nat.sqrt_eq',split] at six
  have lengths := ((Nat.perm_primeFactorsList_mul kn dp.ne').filter (fun t : ℕ => decide (t%4=1))).length_eq
  change (splitPrimeFactors (k*d)).length=_ at lengths
  rw [←scale,List.filter_append,List.length_append] at lengths
  change (splitPrimeFactors e).length=(splitPrimeFactors k).length+(splitPrimeFactors d).length at lengths
  rw [split] at lengths
  exact ⟨by omega,k,scale,List.length_eq_zero_iff.mp (by omega)⟩

#print axioms six_split_in_original_scale
#print axioms six_factor_denominators
end MagicSquareCenter.TripleLightDenominators
