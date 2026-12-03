import MagicSquareResearch.CenterOffsetDenominatorProfileRows
import MagicSquareResearch.CenterOffsetDenominatorProfileArithmetic

/-! A rank-three test using only the four reduced denominators and integer gcds. -/
namespace MagicSquareCenter.OffsetDenominator.Profile
open ThreePrimeResidual GaussianWords PhaseRelations SquarefreeDoublePair

/-- B indexes row types. A sorted column of coefficient 2 records one entire
prime group in its gcd. Both groups of full rows occur in the complement. -/
structure Grouped (e : ℕ) (a b : ℤ) (σ : Equiv.Perm (Fin 4)) (B : Fin 4 → ℕ) : Prop where
  center : (∏ t, B t)=e
  large : ∀ t, 1<B t
  coprime : ∀ {t u}, t≠u → (B t).Coprime (B u)
  gcds : ∀ l, offsetGCD e a b (σ.symm l)=![1,1,B 1,B 0] l
  den : ∀ j, (normalizedCorner e (directions a b j)).den=(e/offsetGCD e a b j)^2

variable {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
  (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
  (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
  (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
  (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
  (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)

include he sf prim distinct sq norm bound fit in
theorem fixed_normal_groups (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (K : coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    ∃ F : e.primeFactors → Fin 4, Function.Surjective F ∧
      (∀ i : e.primeFactors, HasType σ sg (fun j => weight (e.factorization i) (idx i j)) (F i)) ∧
      Grouped e a b σ (primeGroup F) := by
  obtain ⟨F,onto,T⟩ := type_assignment he sf prim distinct sq π idx norm bound fit σ sg K
  let B := primeGroup F
  have E := group_product sf F
  have dvdE (t) : B t ∣ e := E ▸ Finset.dvd_prod_of_mem B (Finset.mem_univ t)
  have sup (i : e.primeFactors) (t) : (i:ℕ) ∣ B t ↔ F i=t := by
    rw [show B t=primeGroup F t from rfl,group_support F t (Nat.mem_primeFactors.mp i.property).1]
    constructor
    · rintro ⟨l,H,L⟩
      exact (congrArg F (Subtype.ext H).symm).trans L
    · exact fun H => ⟨i,rfl,H⟩
  have phys := squarefree_column he sf prim distinct sq π idx norm bound fit
  refine ⟨F,onto,T,E,?_,fun ne => groups_coprime F ne,?_,fun j => (phys j).1⟩
  · intro t
    obtain ⟨i,I⟩ := onto t
    exact (Nat.mem_primeFactors.mp i.property).1.one_lt.trans_le
      (Nat.le_of_dvd ((sf.squarefree_of_dvd (dvdE t)).ne_zero.bot_lt) ((sup i t).mpr I))
  · intro l
    let V : Fin 4 → ℕ := ![1,1,B 1,B 0]
    have VE : V l ∣ e := by fin_cases l <;> first | exact one_dvd _ | exact dvdE _
    apply (Nat.Squarefree.ext_iff (sf.squarefree_of_dvd (Nat.gcd_dvd_left ..))
      (sf.squarefree_of_dvd VE)).mpr
    intro p hp
    by_cases pe : p ∣ e
    · let i : e.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pe,he.ne'⟩⟩
      change (i:ℕ) ∣ offsetGCD e a b (σ.symm l) ↔ (i:ℕ) ∣ V l
      rw [(phys _).2 i,zero_iff (T i),σ.apply_symm_apply]
      fin_cases l <;> simp [V,sup,show ¬(i:ℕ) ∣ 1 from hp.not_dvd_one]
    · exact ⟨fun h => (pe (h.trans (Nat.gcd_dvd_left ..))).elim,fun h => (pe (h.trans VE)).elim⟩

theorem Grouped.group_dvd {σ B} (P : Grouped e a b σ B) (t : Fin 4) : B t ∣ e :=
  P.center ▸ Finset.dvd_prod_of_mem B (Finset.mem_univ t)

theorem Grouped.residual {σ B} (P : Grouped e a b σ B) :
    B 1*B 0 ∣ e ∧ e/(B 1*B 0)=B 2*B 3 := by
  have E : e=(B 1*B 0)*(B 2*B 3) := by
    rw [←P.center,Fin.prod_univ_four]
    ac_rfl
  rw [E]
  exact ⟨dvd_mul_right ..,Nat.mul_div_cancel_left _ (Nat.mul_pos (by have := P.large 1; omega)
    (by have := P.large 0; omega))⟩

theorem Grouped.full_avoids {σ B} (P : Grouped e a b σ B) {t : Fin 4} (full : 2≤t.val)
    {p : ℕ} (prime : p.Prime) (pd : p ∣ B t) (j : Fin 4) : ¬p ∣ (directions a b j).natAbs := by
  intro hd
  have G := Nat.dvd_gcd (pd.trans (P.group_dvd t)) hd
  change p ∣ offsetGCD e a b j at G
  have eq := P.gcds (σ j)
  rw [σ.symm_apply_apply] at eq
  rw [eq] at G
  have bad (u : Fin 4) (ne : t≠u) (h : p ∣ B u) : False :=
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,pd,h⟩) (P.coprime ne)
  generalize σ j=l at G
  fin_cases l
  · exact prime.not_dvd_one G
  · exact prime.not_dvd_one G
  · exact bad 1 (by rintro rfl; norm_num at full) G
  · exact bad 0 (by rintro rfl; norm_num at full) G

/-- This predicate has no Gaussian or matrix data. σ maps each physical
column to its position in increasing order of absolute relation coefficient. -/
def ArithmeticTest (e : ℕ) (a b : ℤ) (σ : Equiv.Perm (Fin 4)) : Prop :=
  let g := offsetGCD e a b (σ.symm 2)
  let h := offsetGCD e a b (σ.symm 3)
  (∀ l, offsetGCD e a b (σ.symm l)=![1,1,g,h] l) ∧
  (∀ l, (normalizedCorner e (directions a b (σ.symm l))).den=![e^2,e^2,(e/g)^2,(e/h)^2] l) ∧
  1<g ∧ 1<h ∧ g.Coprime h ∧ g*h ∣ e ∧
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p*q ∣ e/(g*h) ∧
    ∀ j, ¬p ∣ (directions a b j).natAbs ∧ ¬q ∣ (directions a b j).natAbs

theorem Grouped.test {σ B} (P : Grouped e a b σ B) : ArithmeticTest e a b σ := by
  unfold ArithmeticTest
  dsimp only
  rw [P.gcds 2,P.gcds 3]
  change (∀ l, offsetGCD e a b (σ.symm l)=![1,1,B 1,B 0] l) ∧ _
  refine ⟨P.gcds,?_,P.large 1,P.large 0,P.coprime (by decide),P.residual.1,?_⟩
  · intro l
    rw [P.den,P.gcds]
    fin_cases l <;> simp
  · let p := (B 2).minFac
    let q := (B 3).minFac
    have pp : p.Prime := Nat.minFac_prime (by have := P.large 2; omega)
    have qp : q.Prime := Nat.minFac_prime (by have := P.large 3; omega)
    have pd : p ∣ B 2 := Nat.minFac_dvd _
    have qd : q ∣ B 3 := Nat.minFac_dvd _
    have N : p≠q := fun Z => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pd,Z ▸ qd⟩)
      (P.coprime (show (2:Fin 4)≠3 by decide))
    refine ⟨p,q,pp,qp,N,?_,fun j => ⟨P.full_avoids (by decide : 2≤(2:Fin 4).val) pp pd j,
      P.full_avoids (by decide : 2≤(3:Fin 4).val) qp qd j⟩⟩
    change p*q ∣ e/(B 1*B 0)
    rw [P.residual.2]
    exact mul_dvd_mul pd qd

include he sf prim distinct sq norm bound fit in
theorem rank_three_test (rank : (valuationMatrix e idx).rank≤3) :
    ∃ σ sg, coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      ArithmeticTest e a b σ := by
  obtain ⟨σ,sg,K⟩ := normal_exists he sf prim distinct sq π idx norm bound fit rank
  obtain ⟨_,_,_,P⟩ := fixed_normal_groups he sf prim distinct sq π idx norm bound fit σ sg K
  exact ⟨σ,sg,K,P.test⟩

include he sf prim distinct sq norm bound fit in
/-- Failure of the arithmetic test forces full rank for every physical fit. -/
theorem rank_four_of_failed_test (fail : ¬∃ σ, ArithmeticTest e a b σ) :
    (valuationMatrix e idx).rank=4 := by
  have cap := (valuationMatrix e idx).rank_le_card_width
  rw [Fintype.card_fin] at cap
  by_contra ne
  obtain ⟨σ,_,_,T⟩ := rank_three_test he sf prim distinct sq π idx norm bound fit (by omega)
  exact fail ⟨σ,T⟩

/-- Recover the gcd with the center from one reduced denominator. -/
theorem Grouped.recover_gcd {σ B} (P : Grouped e a b σ B) (he : 0<e) (j : Fin 4) :
    e/(normalizedCorner e (directions a b j)).den.sqrt=offsetGCD e a b j := by
  let g := offsetGCD e a b j
  have gd : g ∣ e := Nat.gcd_dvd_left ..
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ he
  rw [P.den,Nat.sqrt_eq']
  change e/(e/g)=g
  obtain ⟨n,E⟩ := gd
  have np : 0<n := Nat.pos_of_ne_zero (fun z => by simp [E,z] at he)
  rw [E,Nat.mul_div_cancel_left _ gp,Nat.mul_div_cancel _ np]

/-- Test on the four denominators alone, with no supplied factorization of the words. -/
def DenominatorTest (e : ℕ) (D : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) : Prop :=
  let g := e/(D (σ.symm 2)).sqrt
  let h := e/(D (σ.symm 3)).sqrt
  (∀ l, D (σ.symm l)=![e^2,e^2,(e/g)^2,(e/h)^2] l) ∧
  1<g ∧ 1<h ∧ g.Coprime h ∧ g*h ∣ e ∧
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p*q ∣ e/(g*h)

theorem Grouped.denominator_test {σ B} (P : Grouped e a b σ B) (he : 0<e) :
    DenominatorTest e (fun j => (normalizedCorner e (directions a b j)).den) σ := by
  unfold DenominatorTest
  dsimp only
  rw [P.recover_gcd he,P.recover_gcd he]
  obtain ⟨_,D,G,H,C,V,p,q,pp,qp,N,L,_⟩ := P.test
  exact ⟨D,G,H,C,V,p,q,pp,qp,N,L⟩

include he sf prim distinct sq norm bound fit in
theorem rank_four_of_denominators
    (fail : ¬∃ σ, DenominatorTest e (fun j => (normalizedCorner e (directions a b j)).den) σ) :
    (valuationMatrix e idx).rank=4 := by
  have cap := (valuationMatrix e idx).rank_le_card_width
  rw [Fintype.card_fin] at cap
  by_contra ne
  obtain ⟨σ,sg,K⟩ := normal_exists he sf prim distinct sq π idx norm bound fit (by omega)
  obtain ⟨_,_,_,P⟩ := fixed_normal_groups he sf prim distinct sq π idx norm bound fit σ sg K
  exact fail ⟨σ,P.denominator_test he⟩

#print axioms rank_four_of_denominators
#print axioms fixed_normal_groups
#print axioms rank_three_test
#print axioms rank_four_of_failed_test
end MagicSquareCenter.OffsetDenominator.Profile
