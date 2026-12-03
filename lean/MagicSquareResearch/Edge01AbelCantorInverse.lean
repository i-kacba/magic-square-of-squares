import MagicSquareResearch.Edge01AbelCantorCoefficients
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Exact inverses of linear and quadratic Cantor remainders. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

open Polynomial
noncomputable section

abbrev M := ZMod (43^2)

def quadratic {S : Type*} [Ring S] (a b : S) : S[X] := X^2+C b*X+C a
def linear {S : Type*} [Ring S] (a b : S) : S[X] := C a+C b*X

theorem map_quadratic {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (a b : S) :
    (quadratic a b).map f=quadratic (f a) (f b) := by
  simp only [quadratic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C]

theorem map_linear {S T : Type*} [Ring S] [Ring T] (f : S →+* T) (a b : S) :
    (linear a b).map f=linear (f a) (f b) := by
  simp only [linear,Polynomial.map_add,Polynomial.map_mul,map_X,map_C]

theorem quadratic_monic {S : Type*} [Ring S] [Nontrivial S] (a b : S) :
    (quadratic a b).Monic := (isMonicOfDegree_add_add_two b a).monic

private theorem linear_of_degree {S : Type*} [Semiring S] {p : S[X]}
    (d : p.natDegree≤1) : p=C (p.coeff 0)+C (p.coeff 1)*X := by
  rw [add_comm]
  exact eq_X_add_C_of_natDegree_le_one d

theorem linear_remainder {a b : R} (g : R[X]) :
    g %ₘ quadratic a b=linear ((g %ₘ quadratic a b).coeff 0) ((g %ₘ quadratic a b).coeff 1) := by
  apply linear_of_degree
  have E := (isMonicOfDegree_add_add_two b a).natDegree_eq
  change (quadratic a b).natDegree=2 at E
  have h : quadratic a b≠1 := by
    intro z
    rw [z,natDegree_one] at E
    omega
  have hlt := natDegree_modByMonic_lt g (quadratic_monic a b) h
  rw [E] at hlt
  omega

/-- A certified division in the finite coefficient ring determines exactly
the reduction of the rational quotient and remainder. -/
theorem lift_division {g u : R[X]} (um : u.Monic) (q r : M[X])
    (certificate : r+u.map reduction*q=g.map reduction)
    (degree_bound : r.degree<(u.map reduction).degree) :
    (g /ₘ u).map reduction=q ∧ (g %ₘ u).map reduction=r := by
  obtain ⟨eq₁,eq₂⟩ := div_modByMonic_unique q r (um.map reduction) ⟨certificate,degree_bound⟩
  rw [map_divByMonic reduction um,map_modByMonic reduction um,eq₁,eq₂]
  exact ⟨rfl,rfl⟩

/-- The inverse is computed by the norm of the degree-one remainder.
A recorded modular inverse of the norm lifts to the exact reciprocal. -/
theorem invert_quadratic {g : R[X]} {a b : R}
    {r₀ r₁ i : M}
    (rem : (g %ₘ quadratic a b).map reduction=linear r₀ r₁)
    (norm_inv : (r₀^2-r₀*r₁*reduction b+r₁^2*reduction a)*i=1) :
    ∃ w : R[X], quadratic a b∣g*w-1 ∧
      w.map reduction=linear ((r₀-r₁*reduction b)*i) (-r₁*i) := by
  let r := g %ₘ quadratic a b
  let p := r.coeff 0
  let q := r.coeff 1
  have Hp : reduction p=r₀ := by
    have H := congrArg (fun f : M[X] => f.coeff 0) rem
    change (r.map reduction).coeff 0=(linear r₀ r₁).coeff 0 at H
    simpa [p,linear] using H
  have Hq : reduction q=r₁ := by
    have H := congrArg (fun f : M[X] => f.coeff 1) rem
    change (r.map reduction).coeff 1=(linear r₀ r₁).coeff 1 at H
    simpa [q,linear,coeff_C_mul,coeff_X] using H
  let N := p^2-p*q*b+q^2*a
  obtain ⟨k,hk,rk⟩ := lift_inverse (x:=N) (b:=i)
    (by simpa only [N,map_sub,map_add,map_mul,map_pow,Hp,Hq] using norm_inv)
  let w := linear ((p-q*b)*k) (-q*k)
  have ex : r=linear p q := linear_remainder g
  have ident : r*w-1 = -(C (q^2*k))*quadratic a b := by
    rw [ex]
    dsimp only [w,linear,quadratic]
    have H : C N*C k=1 := by rw [←map_mul,hk,map_one]
    dsimp only [N] at H
    simp only [map_add,map_sub,map_mul,map_pow,map_neg] at H ⊢
    linear_combination H
  have E := modByMonic_add_div g (quadratic a b)
  refine ⟨w,?_,?_⟩
  · have Z : g*w-1=(quadratic a b)*((g /ₘ quadratic a b)*w-C (q^2*k)) := by
      change r+(quadratic a b)*(g /ₘ quadratic a b)=g at E
      linear_combination -w*E+ident
    exact ⟨_,Z⟩
  · simp only [w,map_linear,map_sub,map_mul,map_neg,Hp,Hq,rk]

/-- At a linear monic abscissa, the remainder is a constant. -/
theorem invert_linear {g : R[X]} {a : R} {r i : M}
    (ha : (g %ₘ (X+C a)).map reduction=C r) (inv : r*i=1) :
    ∃ w : R[X], X+C a∣g*w-1 ∧ w.map reduction=C i := by
  let p := (g %ₘ (X+C a)).coeff 0
  have eq : g %ₘ (X+C a)=C p := by
    have mono : (X+C a).Monic := monic_X_add_C a
    have ne : (X+C a:R[X])≠1 := by
      intro h
      have E := congrArg (fun f : R[X] => f.coeff 1) h
      have H : (1:R)=0 := by simpa [coeff_X,coeff_C,coeff_one] using E
      exact one_ne_zero H
    have d := natDegree_modByMonic_lt g mono ne
    rw [natDegree_X_add_C] at d
    exact eq_C_of_natDegree_eq_zero (by omega)
  have pr : reduction p=r := by
    rw [eq,map_C] at ha
    exact C_injective ha
  obtain ⟨k,hk,rk⟩ := lift_inverse (x:=p) (b:=i) (by rwa [pr])
  refine ⟨C k,?_,by rw [map_C,rk]⟩
  have e := modByMonic_add_div g (X+C a)
  rw [eq] at e
  have hC : C p*C k=1 := by rw [←map_mul,hk,map_one]
  refine ⟨(g /ₘ (X+C a))*C k,?_⟩
  linear_combination -C k*e+hC

#print axioms lift_division
#print axioms invert_quadratic
#print axioms invert_linear

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

