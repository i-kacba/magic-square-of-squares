import MagicSquareResearch.DoubleDepthTripleLight

/-! The two partial factors at primes five modulo eight occupy opposite
corner directions whenever both occur in the denominator overlap. -/
namespace MagicSquareCenter.DoubleDepthCorners

open ThreePrimeResidual PhaseRelations OffsetProductOverlap

theorem separate_five_mod_eight {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e p q r : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p5 : p%8=5) (q5 : q%8=5) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    cornerLCM D=(p^2*q^2*r)^2 → denominatorOverlap D=(p*q)^2 →
      (((D 0).factorization p=2 ∧ (D 1).factorization q=2) ∨
       ((D 1).factorization p=2 ∧ (D 0).factorization q=2)) ∧
      (r%8=5 → ∀ j : Fin 4, 2≤j.val → D j=cornerLCM D) := by
  intro D lcm overlap
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨w,W,F⟩ := SquareSignedSubsets.exact_grid_words (board ▸ sq)
  obtain ⟨d,u,v,z,dp,prim,inj,square,_,_,_,E,L,_⟩ :=
    primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w W (fun t => congrArg abs (F t))
  change D=offsetDens d u v at E
  change cornerLCM D=d^2 at L
  have root : d=p^2*q^2*r := Nat.pow_left_injective (by decide : 2≠0) (L.symm.trans lcm)
  have a0 : grid ((d:ℤ)^2) u v 0 0-grid ((d:ℤ)^2) u v 1 1=u := by simp [grid]
  have b0 : grid ((d:ℤ)^2) u v 0 2-grid ((d:ℤ)^2) u v 1 1=v := by simp [grid]
  have exacts := (five_factor_double_pair_offsets (grid_lines ((d:ℤ)^2) u v) inj square
    (e:=d) rfl root hp hq hr pq pr qr).2
  simp only [a0,b0,←E] at exacts
  have first : p^2<(p*q)^2 := by
    exact Nat.pow_lt_pow_left (by nlinarith only [hp.two_le,hq.two_le,Nat.mul_le_mul_left p hq.two_le]) (by decide)
  have second : q^2<(p*q)^2 := by
    exact Nat.pow_lt_pow_left (by nlinarith only [hp.two_le,hq.two_le,Nat.mul_le_mul_right q hp.two_le]) (by decide)
  have both : ExactColumn d u v p 2 2 4 ∧ ExactColumn d u v q 2 2 4 := by
    rcases exacts with ⟨h,_,_⟩|⟨h,_,_⟩|⟨_,x,y⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨x,y⟩
  obtain ⟨jp,_,P,_⟩ := both.1
  obtain ⟨jq,_,Q,_⟩ := both.2
  have depth := three_prime_depths root hp hq hr
  have vp : d.factorization p=2 := by simp [depth,pq,pr]
  have vq : d.factorization q=2 := by simp [depth,pq.symm,qr]
  have vr : d.factorization r=1 := by simp [depth,pr.symm,qr.symm]
  have full (t : ℕ) (ht : t.Prime) (mod5 : t%8=5) (j : Fin 4) (edge : 2≤j.val) :
      (offsetDens d u v j).factorization t=2*d.factorization t := by
    have le := denominator_exponent dp inj t j
    by_contra ne
    have res := edge_drop_mod_eight dp ht prim inj square edge (show
      (offsetDens d u v j).factorization t < 2*d.factorization t by omega)
    omega
  have lcP : jp.val<2 := by
    by_contra! h
    have := full p hp p5 jp h
    omega
  have lcQ : jq.val<2 := by
    by_contra! h
    have := full q hq q5 jq h
    omega
  have pn : (D jp).factorization p=2 := by rwa [E]
  have qn : (D jq).factorization q=2 := by rwa [E]
  have ne : jp≠jq := by
    rintro rfl
    have edge := (shared_denominator_all_scales lines center distinct sq hp hq hr pq pr qr jp lcm pn qn).1
    omega
  constructor
  · rcases (show jp=0 ∨ jp=1 by omega) with rfl|rfl
    · exact Or.inl ⟨pn,(show jq=1 by omega) ▸ qn⟩
    · exact Or.inr ⟨pn,(show jq=0 by omega) ▸ qn⟩
  · intro r5 j edge
    have pv : (offsetDens d u v j).factorization p=4 := by rw [full p hp p5 j edge,vp]
    have qv : (offsetDens d u v j).factorization q=4 := by rw [full q hq q5 j edge,vq]
    have rv : (offsetDens d u v j).factorization r=2 := by rw [full r hr r5 j edge,vr]
    rw [lcm,E,denominator_from_three_exponents dp root hp hq hr pq pr qr j pv qv rv]
    ring

#print axioms separate_five_mod_eight
end MagicSquareCenter.DoubleDepthCorners
