import MagicSquareResearch.WitnessQuarticOrbit
import MagicSquareResearch.WitnessEllipticLift

/-! Arithmetic certificates for two independent directions on the quartic curves. -/

namespace MagicSquares.Witness.QuarticLattice
open QuarticOrbit

def k : ℚ := 420^2
def P : ℚ × ℚ := (1225,45325)
def Q : ℚ × ℚ := (441,12789)
def R : ℚ × ℚ := (-90,1800)
def S : ℚ × ℚ := (240,1800)
def k210 : ℚ := -(210^2)

def onCurve (c : ℚ) (p : ℚ × ℚ) : Prop := p.2^2=p.1*(p.1^2+c)
def neg (p : ℚ × ℚ) : ℚ × ℚ := (p.1,-p.2)

def isogeny (p : ℚ × ℚ) : ℚ × ℚ :=
  ((p.1+k/p.1)/4,p.2*(1-k/p.1^2)/8)

/-- Arithmetic input for independence via the normalized 2-isogeny. -/
theorem independent_direction_data :
    let U := addAffine k210 R S
    onCurve k P ∧ onCurve k Q ∧ onCurve k210 R ∧ onCurve k210 S ∧
    P.1=(35:ℚ)^2 ∧ Q.1=(21:ℚ)^2 ∧
    isogeny P=addAffine k210 U U ∧ isogeny Q=neg (addAffine k210 R R) := by
  unfold onCurve k P Q R S k210 neg isogeny addAffine
  decide +kernel

/-- The numerators are odd and the denominators have valuation two. -/
theorem even_sum_formal_group_data :
    let f : Fin 3 → ℚ := ![(addAffine k P P).1,(addAffine k Q Q).1,(addAffine k P Q).1]
    ∀ i : Fin 3, (f i).num%2=1 ∧ (f i).den%8=4 := by
  unfold k P Q addAffine
  decide +kernel

theorem even_sum_mem {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    {p q : G} (h₂ : (2:ℤ) • p ∈ H) (hadd : p+q ∈ H)
    {m n : ℤ} (h : (m+n)%2=0) : m • p+n • q ∈ H := by
  have hindex : (m-n)/2*2+n=m := by omega
  have heq : ((m-n)/2) • ((2:ℤ) • p)+n • (p+q)=m • p+n • q := by
    rw [smul_smul,smul_add,←add_assoc,←add_smul,hindex]
  rw [←heq]
  exact H.add_mem (H.zsmul_mem h₂ _) (H.zsmul_mem hadd _)

private def count (p : ℕ) [Fintype (ZMod p)] : ℕ :=
  1+((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun P => P.2^2=P.1*(P.1^2+420^2))).card

theorem torsion_data : count 11=12 ∧ count 19=20 ∧ ¬ IsSquare (840:ℚ) := by
  unfold count
  decide +kernel

/-- `8P` and `P−Q` have formal parameter of valuation three. The two
unit representatives have abscissae 9 and 1 modulo 16. -/
theorem mod_eight_data :
    let p₂ := addAffine k P P
    let p₃ := addAffine k p₂ P
    let p₄ := addAffine k p₂ p₂
    let p₈ := addAffine k p₄ p₄
    let delta := addAffine k P (neg Q)
    let f : Fin 2 → ℚ := ![p₈.1,delta.1]
    (∀ i : Fin 2, (f i).num%2=1 ∧ (f i).den%128=64) ∧
    P.1.den=1 ∧ P.1.num%16=9 ∧
    p₃.1.den%2=1 ∧ p₃.1.num%16=(p₃.1.den:ℤ)%16 := by
  unfold k P Q neg addAffine
  decide +kernel

private def positiveMultiple (seed : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => seed
  | i+1 => addAffine k (positiveMultiple seed i) seed

/-- `2P+5Q` on `20/21`, with a second slope above the previous catalogue. -/
theorem maximal_example :
    let point := addAffine k (addAffine k P P) (positiveMultiple Q 4)
    let z : ℚ := 20/21
    let x : ℚ := 3612204939733321/25583021153385809
    let q := x^2/z
    let C := center x z
    let D := difference x z
    let A := 2*(x^2-1)*(z^2-x^2)
    onCurve k point ∧ point.1=(21:ℚ)^2*x^2 ∧
    0<x ∧ x^2≠1 ∧ x^2≠z^2 ∧ IsSquare (1+z^2) ∧ IsSquare (x^4+z^2) ∧
    q.num^2+(q.den:ℤ)^2=13092687015648118531621559939606189^2 ∧
    q.num^2+(q.den:ℤ)^2>(2:ℤ)^40 ∧
    0 < |A| ∧ 0 < D ∧ |A|+D < C ∧ |A| ≠ D ∧ |A| ≠ 2*D ∧ D ≠ 2*|A| ∧
    IsSquare (C+A) ∧ IsSquare (C-A) ∧ TripleFails C D := by
  unfold positiveMultiple onCurve k P Q addAffine center difference TripleFails
  decide +kernel

#print axioms independent_direction_data
#print axioms even_sum_formal_group_data
#print axioms even_sum_mem
#print axioms torsion_data
#print axioms mod_eight_data
#print axioms maximal_example

end MagicSquares.Witness.QuarticLattice
