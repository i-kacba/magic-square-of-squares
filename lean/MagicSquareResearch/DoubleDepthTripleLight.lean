import MagicSquareResearch.DoubleDepthCornerDenominators

/-! The exact four physical denominators of a signed 1,1,1,2 relation. -/
namespace MagicSquareCenter.DoubleDepthCorners

open ThreePrimeResidual PhaseRelations OffsetProductOverlap GlobalQuartet AllDepthTripleLight

theorem denominator_from_three_exponents {d p q r : ℕ} {u v : ℤ} (dp : 0<d) (root : d=p^2*q^2*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (j : Fin 4) {i k l : ℕ} (P : (offsetDens d u v j).factorization p=i)
    (Q : (offsetDens d u v j).factorization q=k) (R : (offsetDens d u v j).factorization r=l) :
    offsetDens d u v j=p^i*q^k*r^l := by
  let D := offsetDens d u v j
  have pos : 0<D := Rat.den_pos _
  have sub : D∣d^2 := by
    change (normalizedCorner d (directions u v j)).den ∣ _
    rw [corner_den dp]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have Le := (Nat.factorization_le_iff_dvd pos.ne' (pow_ne_zero 2 dp.ne')).mpr sub
  have fact (t : ℕ) : (p^i*q^k*r^l).factorization t =
      (if p=t then i else 0)+(if q=t then k else 0)+(if r=t then l else 0) := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
        (pow_ne_zero _ hr.ne_zero),Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
        (pow_ne_zero _ hq.ne_zero),hp.factorization_pow,hq.factorization_pow,hr.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.single_apply]
  apply Nat.factorization_inj pos.ne' (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero))
  ext t
  rw [fact]
  by_cases tp : p=t
  · subst t
    simpa [pq.symm,pr.symm,D] using P
  by_cases tq : q=t
  · subst t
    simpa [pq,qr.symm,D] using Q
  by_cases tr : r=t
  · subst t
    simpa [pr,qr,D] using R
  have zero := Le t
  simp [Nat.factorization_pow,Finsupp.smul_apply,three_prime_depths root hp hq hr,
    Ne.symm tp,Ne.symm tq,Ne.symm tr] at zero
  simpa [tp,tq,tr] using zero

/-- At every scale with the indicated corner lcm, a signed 1112 relation has
two full denominators, one reduced edge denominator, and one other reduced
denominator. All statements refer to the original physical column labels. -/
theorem signed_triple_light_denominators {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e p q r : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (normal : (fun j => (coefficient heavy sg j : ℚ)) ∈ torsionRelations w) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    cornerLCM D=(p^2*q^2*r)^2 →
    2≤heavy.val ∧ p%8=1 ∧ q%8=1 ∧ denominatorOverlap D=(p*q)^2 ∧
      D heavy=(p*q*r)^2 ∧ ∃ light : Fin 4, light≠heavy ∧ D light=(p*q)^4 ∧
        (∀ t, t≠heavy → t≠light → D t=cornerLCM D) ∧ (2≤light.val → r%8=1) := by
  intro D lcm
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,z,dp,prim,inj,square,norm,fits,phase,E,L,_⟩ :=
    primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  change D=offsetDens d u v at E
  change cornerLCM D=d^2 at L
  have root : d=p^2*q^2*r := Nat.pow_left_injective (by decide : 2≠0) (L.symm.trans lcm)
  have a0 : grid ((d:ℤ)^2) u v 0 0-grid ((d:ℤ)^2) u v 1 1=u := by simp [grid]
  have b0 : grid ((d:ℤ)^2) u v 0 2-grid ((d:ℤ)^2) u v 1 1=v := by simp [grid]
  have profile := five_factor_triple_light_offsets (grid_lines ((d:ℤ)^2) u v) inj square
    (e:=d) rfl root hp hq hr pq pr qr z norm (by simpa only [a0,b0] using fits) heavy sg (phase ▸ normal)
  simp only [a0,b0] at profile
  obtain ⟨_,overlap,both,light,ne,_,zero,other⟩ := profile
  obtain ⟨_,P,othersP⟩ := both p (Or.inl rfl)
  obtain ⟨_,Q,othersQ⟩ := both q (Or.inr rfl)
  have Pd : (D heavy).factorization p=2 := by rwa [E]
  have Qd : (D heavy).factorization q=2 := by rwa [E]
  obtain ⟨edge,p8,q8,_⟩ := shared_denominator_all_scales lines center distinct sq hp hq hr pq pr qr
    heavy lcm Pd Qd
  have den := denominator_from_three_exponents (u:=u) (v:=v) dp root hp hq hr pq pr qr
  have atHeavy := den heavy P Q (other heavy ne.symm).2
  have atLight := den light (othersP light ne).2 (othersQ light ne).2 zero
  refine ⟨edge,p8,q8,by rwa [E],?_,light,ne,?_,?_,?_⟩
  · rw [E,atHeavy]
    ring
  · rw [E,atLight]
    ring
  · intro j nh nl
    have V := den j (othersP j nh).2 (othersQ j nh).2 (other j nl).2
    rw [lcm,E,V]
    ring
  · intro le
    apply edge_drop_mod_eight dp hr prim inj square le
    rw [zero,three_prime_depths root hp hq hr]
    simp [pr.symm,qr.symm]

#print axioms denominator_from_three_exponents
#print axioms signed_triple_light_denominators
end MagicSquareCenter.DoubleDepthCorners
