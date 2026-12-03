import MagicSquareResearch.TripleLightDenominatorRows

/-! Arithmetic tests on the four reduced denominators at every height. -/
namespace MagicSquareCenter.TripleLightDenominators

open ThreePrimeResidual PhaseRelations OffsetProductOverlap AllDepthTripleLight

private theorem arithmetic_row (k : ℕ) {h t : Fin 4} (ne : t≠h) (b : Bool) (v : Fin 4 → ℕ)
    (row : ∀ j, v j=if j=(if b then h else t) then (if b then k else 0) else 2*k) :
    let m := min (min (v 0) (v 1)) (min (v 2) (v 3))
    v h+(∑ j,v j)=8*k ∧ v h+m=2*k ∧ m≤v h := by
  dsimp only
  have le : k≤2*k := by omega
  cases b <;> fin_cases h <;> fin_cases t <;>
    simp_all [Fin.sum_univ_four] <;> omega

private theorem grid_laws {d : ℕ} {a b : ℤ} (dp : 0<d)
    (prim : Primitive (grid ((d:ℤ)^2) a b)) (inj : (grid ((d:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((d:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=d^2) (fit : ∀ j, |offset (w j)|=|directions a b j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    let D := offsetDens d a b
    D h*(∏ j,D j)=(d^2)^4 ∧ D h*fourGCD D=d^2 ∧ fourGCD D∣D h ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p^2*q^2∣fourGCD D ∧
        ∀ j, j≠h → (D j).factorization p=2*(D h).factorization p ∧
          (D j).factorization q=2*(D h).factorization q := by
  intro D
  obtain ⟨tag,half,light,⟨p,q,P,Q,tags⟩,even,rows⟩ := physical_denominator_rows dp prim inj sq w wn fit h sg rel
  have pos (j) : 0<D j := Rat.den_pos _
  have gpos : 0<fourGCD D := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (pos 0))
  have gval (t : ℕ) : (fourGCD D).factorization t =
      min (min ((D 0).factorization t) ((D 1).factorization t))
        (min ((D 2).factorization t) ((D 3).factorization t)) := by
    rw [fourGCD,Nat.factorization_gcd (Nat.gcd_pos_of_pos_left _ (pos 0)).ne'
      (Nat.gcd_pos_of_pos_left _ (pos 2)).ne',Nat.factorization_gcd (pos 0).ne' (pos 1).ne',
      Nat.factorization_gcd (pos 2).ne' (pos 3).ne']
    rfl
  have invariants (t : ℕ) :
      (D h).factorization t + (∑ j,(D j).factorization t)=8*d.factorization t ∧
      (D h).factorization t+(fourGCD D).factorization t=2*d.factorization t ∧
      (fourGCD D).factorization t≤(D h).factorization t := by
    rw [gval]
    by_cases mem : t∈d.primeFactors
    · let i : d.primeFactors := ⟨t,mem⟩
      exact arithmetic_row (d.factorization i) (light i) (half i) (fun j => (D j).factorization t) (rows i)
    · have vd : d.factorization t=0 := by
        simpa only [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] using mem
      have v (j) : (D j).factorization t=0 := denominator_supported dp j t mem
      simp [v,vd]
  have prodpos : (∏ j,D j)≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (pos j).ne')
  have d2 : d^2≠0 := pow_ne_zero 2 dp.ne'
  refine ⟨?_,?_,(Nat.factorization_le_iff_dvd gpos.ne' (pos h).ne').mp (fun t => (invariants t).2.2),?_⟩
  · apply Nat.factorization_inj (mul_ne_zero (pos h).ne' prodpos) (pow_ne_zero 4 d2)
    ext t
    rw [Nat.factorization_mul (pos h).ne' prodpos,Finsupp.add_apply,Nat.factorization_prod_apply
      (fun j _ => (pos j).ne'),Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply]
    simpa [smul_eq_mul,←mul_assoc] using (invariants t).1
  · apply Nat.factorization_inj (mul_ne_zero (pos h).ne' gpos.ne') d2
    ext t
    rw [Nat.factorization_mul (pos h).ne' gpos.ne',Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply]
    exact (invariants t).2.1
  · have vp (i : d.primeFactors) (H : half i=true) : (D h).factorization i=d.factorization i := by
      simpa [H,D] using rows i h
    have vp' (i : d.primeFactors) (H : half i=true) (j : Fin 4) (ne : j≠h) :
        (D j).factorization i=2*(D h).factorization i := by
      rw [vp i H]
      simpa [H,ne,D] using rows i j
    have power (i : d.primeFactors) (H : half i=true) : (i:ℕ)^2∣fourGCD D := by
      have eq := (invariants i).2.1
      rw [vp i H] at eq
      have hd : 0<d.factorization i := BinaryDepthPhase.depth_pos dp i
      apply ((Nat.mem_primeFactors.mp i.property).1.pow_dvd_iff_le_factorization gpos.ne').mpr
      obtain ⟨k,K⟩ := even i H
      omega
    have hp := (Nat.mem_primeFactors.mp p.property).1
    have hq := (Nat.mem_primeFactors.mp q.property).1
    have pq : (p:ℕ)≠(q:ℕ) := fun eq => tags (congrArg tag (Subtype.val_injective eq))
    exact ⟨p,q,hp,hq,pq,(Nat.coprime_pow_primes 2 2 hp hq pq).mul_dvd_of_dvd_of_dvd
      (power p P) (power q Q),fun j ne => ⟨vp' p P j ne,vp' q Q j ne⟩⟩

theorem denominator_product_laws {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    let L := cornerLCM D
    let B := fourGCD D
    D h*(∏ j,D j)=L^4 ∧ D h*B=L ∧ B∣D h ∧ denominatorOverlap D=B ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p^2*q^2∣B ∧
        ∀ j, j≠h → (D j).factorization p=2*(D h).factorization p ∧
          (D j).factorization q=2*(D h).factorization q := by
  intro D L B
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,z,dp,prim,inj,square,norm,fits,equal,den,lcm,_⟩ :=
    DoubleDepthCorners.primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  obtain ⟨prod,gcd,div,primes⟩ := grid_laws dp prim inj square z norm fits h sg (equal ▸ rel)
  change D=offsetDens d u v at den
  change L=d^2 at lcm
  have G : D h*B=L := by dsimp only [B]; rwa [den,lcm]
  have divides : B∣D h := by dsimp only [B]; rwa [den]
  have pos : 0<B := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Rat.den_pos _))
  refine ⟨by rwa [den,lcm],G,divides,?_,?_⟩
  · change B.gcd (L/B)=B
    rw [←G,Nat.mul_div_cancel _ pos,Nat.gcd_eq_left divides]
  · dsimp only [B]
    rwa [den]

/-- Among the four observed denominators, exactly the doubled column equals lcm/gcd. -/
theorem heavy_recognized_from_denominators {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    let L := cornerLCM D
    let B := fourGCD D
    ∀ j, D j=L/B ↔ j=h := by
  intro D L B j
  obtain ⟨_,eq,div,_,p,q,hp,hq,_,powers,twice⟩ :=
    denominator_product_laws lines center distinct sq w wn fit h sg rel
  change D h*B=L at eq
  have Bpos : 0<B := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Rat.den_pos _))
  rw [←eq,Nat.mul_div_cancel _ Bpos]
  constructor
  · intro E
    by_contra ne
    have H := (twice j ne).1
    change (D j).factorization p=2*(D h).factorization p at H
    rw [E] at H
    have dvd : p^2∣D h := ((dvd_mul_right (p^2) (q^2)).trans powers).trans div
    have large := (hp.pow_dvd_iff_le_factorization (Rat.den_pos _).ne').mp dvd
    change 2 ≤ (D h).factorization p at large
    omega
  · rintro rfl
    rfl

#print axioms heavy_recognized_from_denominators
#print axioms denominator_product_laws
end MagicSquareCenter.TripleLightDenominators
