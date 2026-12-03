import MagicSquareResearch.ThreePrimeLedgerSquare
import MagicSquareResearch.ThreePrimeResidualOtherGrid
import MagicSquareResearch.ThreePrimeResidualEFC
import MagicSquareResearch.ThreePrimeMagicNumbersSix
import MagicSquareResearch.EFESaturatedCertificateCongruence

/-! Apply the known physical exclusions inside the residual sixteen, including
the four EFE exclusions when the generator over the repeated prime is covered. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter Audit

def efeKeys : List ℕ := [1906,2028,2030,2522]

private def excludedName : Fin 6 → String :=
  !["I2:0000/*001/01*1","I2:0000/*011/01*1","I2:0000/*001/010*",
    "I2:0000/*011/011*","I2:0000/0101/*001","I2:0000/0101/*011"]

private def efeName : Fin 4 → String :=
  !["I2:0000/0101/00*1","I2:0000/0011/010*","I2:0000/0011/01*0","I2:0000/0101/01*0"]

theorem efe_keys_count :
    AuditCone.residual.length = 16 ∧
    AuditCone.residual.filter (fun k => efeKeys.contains k) = efeKeys ∧
    efeKeys.length = 4 ∧ efeKeys.Nodup := by decide +kernel

set_option maxRecDepth 8192 in
private theorem table : catalogue.all (fun r => decide (
    (r.1 ∈ AuditCone.residual → r.1 ∉ efeKeys →
      r.2 ∈ MagicNumbers.previousNames ∨ ∃ i, r.2 = excludedName i) ∧
    (r.1 ∈ efeKeys → ∃ i : Fin 4, r.1 = efeKeys[i.val]! ∧ r.2 = efeName i))) = true := by
  decide +kernel

abbrev CoveredGenerator (p : ℕ) (a : G) : Prop :=
  (∃ i, p=EFESaturatedCertificate.primes i) ∨ ∃ i, EFESaturatedCertificate.InListedClass i a

private theorem excluded_ece_efc {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) (i : Fin 6) :
    ¬ Fits (namedWord (excludedName i) a b c) x y := by
  fin_cases i
  · have eq : namedWord "I2:0000/*001/01*1" a b c = ThreePrimeResidual.column false a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/*001/01*1" a b c) x y
    rw [eq]
    exact primitive_grid_avoids_ece he hp hq hr pq pr qr prim sq na nb nc false
  · have eq : namedWord "I2:0000/*011/01*1" a b c = ThreePrimeResidual.column true a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/*011/01*1" a b c) x y
    rw [eq]
    exact primitive_grid_avoids_ece he hp hq hr pq pr qr prim sq na nb nc true
  · have eq : namedWord "I2:0000/*001/010*" a b c = Other.column false a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/*001/010*" a b c) x y
    rw [eq]
    exact Other.primitive_grid_avoids_other_ece he hp hq hr pq pr qr prim sq na nb nc false
  · have eq : namedWord "I2:0000/*011/011*" a b c = Other.column true a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/*011/011*" a b c) x y
    rw [eq]
    exact Other.primitive_grid_avoids_other_ece he hp hq hr pq pr qr prim sq na nb nc true
  · have eq : namedWord "I2:0000/0101/*001" a b c = EFC.column false a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/0101/*001" a b c) x y
    rw [eq]
    exact EFC.primitive_grid_avoids_efc he hp hq hr pq pr qr prim sq na nb nc false
  · have eq : namedWord "I2:0000/0101/*011" a b c = EFC.column true a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/0101/*011" a b c) x y
    rw [eq]
    exact EFC.primitive_grid_avoids_efc he hp hq hr pq pr qr prim sq na nb nc true

private theorem excluded_efe {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) (covered : CoveredGenerator p a) (i : Fin 4) :
    ¬ Fits (namedWord (efeName i) a b c) x y := by
  fin_cases i
  · have eq : namedWord "I2:0000/0101/00*1" a b c = EFEExceptional.column .third a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/0101/00*1" a b c) x y
    rw [eq]
    exact EFESaturatedCertificate.primitive_grid_avoids_efe he hp hq hr pr prim sq .third na nb nc covered
  · have eq : namedWord "I2:0000/0011/010*" a b c = EFEExceptional.column .second a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/0011/010*" a b c) x y
    rw [eq]
    exact EFESaturatedCertificate.primitive_grid_avoids_efe he hp hq hr pr prim sq .second na nb nc covered
  · have eq : namedWord "I2:0000/0011/01*0" a b c = EFEExceptional.column .first a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/0011/01*0" a b c) x y
    rw [eq]
    exact EFESaturatedCertificate.primitive_grid_avoids_efe he hp hq hr pr prim sq .first na nb nc covered
  · have eq : namedWord "I2:0000/0101/01*0" a b c = EFEExceptional.column .fourth a b c := by
      funext j
      fin_cases j <;> rfl
    change ¬ Fits (namedWord "I2:0000/0101/01*0" a b c) x y
    rw [eq]
    exact EFESaturatedCertificate.primitive_grid_avoids_efe he hp hq hr pr prim sq .fourth na nb nc covered

private theorem reduce_named {key : ℕ} {name : String} (listed : (key,name)∈catalogue)
    (mem : key∈AuditCone.residual) {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (inj : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) (fit : Fits (namedWord name a b c) x y) :
    key ∈ efeKeys ∧ ¬ CoveredGenerator p a := by
  have H := of_decide_eq_true (List.all_eq_true.mp table (key,name) listed)
  have efe : key ∈ efeKeys := by
    by_contra n
    rcases H.1 mem n with magic | ⟨i,hi⟩
    · exact MagicNumbers.primitive_grid_avoids_six magic he hp hq hr pq pr qr
        prim inj sq na nb nc fit
    · change name=excludedName i at hi
      rw [hi] at fit
      exact excluded_ece_efc he hp hq hr pq pr qr prim sq na nb nc i fit
  refine ⟨efe,fun covered => ?_⟩
  obtain ⟨i,_,hi⟩ := H.2 efe
  change name=efeName i at hi
  rw [hi] at fit
  exact excluded_efe he hp hq hr pq pr qr prim sq na nb nc covered i fit

/-- An actual representative selects the order of the two lower primes. -/
theorem CertifiedSquare.residual_cases {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (inj : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    (S : CertifiedSquare p q r x y) (mem : S.key∈AuditCone.residual) :
    S.key ∈ efeKeys ∧ ¬ CoveredGenerator p S.a := by
  rcases S.lowerNorms with ⟨nb,nc⟩|⟨nb,nc⟩
  · exact reduce_named S.listed mem he hp hq hr pq pr qr prim inj sq S.ha nb nc S.physical
  · exact reduce_named S.listed mem (by rw [he]; ring : e=p^2*r*q) hp hr hq pr pq qr.symm
      prim inj sq S.ha nb nc S.physical

/-- Applied at the original nine entries with all eight magic lines. -/
theorem primitive_square_residual_cases {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    BalancedExtremeRealization p q r x y ∨
      ∃ S : CertifiedSquare p q r x y,
        (∃ t∈remaining, t.key=S.key ∧ ∃ b∈t.terms, ¬AuditCone.Meets S.primes b) ∨
        (S.key ∈ efeKeys ∧ ¬ CoveredGenerator p S.a) := by
  dsimp only
  rcases primitive_square_ledger lines prim inj sq center he hp hq hr pq pr qr with H|⟨S,h|h⟩
  · exact Or.inl H
  · have norm : g=grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) := by
      calc g = grid (g 1 1) _ _ := ((lines_iff g s).mp lines).2
           _ = _ := congrArg (fun m => grid m (g 0 0-g 1 1) (g 0 2-g 1 1)) center
    exact Or.inr ⟨S,Or.inr (S.residual_cases he hp hq hr pq pr qr
      (norm ▸ prim) (norm ▸ inj) (norm ▸ sq) h)⟩
  · exact Or.inr ⟨S,Or.inl h⟩

#print axioms efe_keys_count
#print axioms CertifiedSquare.residual_cases
#print axioms primitive_square_residual_cases
end ThreePrimeResidual.Physical
