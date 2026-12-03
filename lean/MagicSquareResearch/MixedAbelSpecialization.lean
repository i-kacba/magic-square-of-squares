import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Operations

/-! Specialization of a balanced principal relation across a prime fibre. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Ideal

section

variable {A S : Type*} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
variable (red : A →+* S) {p : A} (pn : p ≠ 0) (ker : RingHom.ker red = Ideal.span {p})

include pn ker

/-- A principal ideal whose generator survives reduction is saturated at
the uniformizer. -/
theorem primitive_principal_saturated {a x : A} (ha : red a ≠ 0)
    (hx : p*x ∈ Ideal.span {a}) : x ∈ Ideal.span {a} := by
  obtain ⟨y,e⟩ := Ideal.mem_span_singleton.mp hx
  have hp : red p = 0 := RingHom.mem_ker.mp (ker.symm ▸ subset_span (Set.mem_singleton p))
  have ey := congrArg red e
  simp only [map_mul,hp,zero_mul] at ey
  have hy : red y = 0 := (mul_eq_zero.mp ey.symm).resolve_left ha
  have m : y ∈ Ideal.span {p} := ker ▸ RingHom.mem_ker.mpr hy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp m
  rw [hz,mul_left_comm a p z] at e
  exact Ideal.mem_span_singleton.mpr ⟨z,mul_left_cancel₀ pn e⟩

/-- An integral ideal with a companion whose product has primitive generator
is also saturated. This is the contraction step for divisor ideals. -/
theorem saturated_of_companion {I J : Ideal A} {u x : A}
    (prod : I*J = Ideal.span {u}) (hu : red u ≠ 0) (hx : p*x ∈ I) :
    x ∈ I := by
  have h : Ideal.span {x} * J ≤ Ideal.span {u} := by
    apply Ideal.span_singleton_mul_le_iff.mpr
    intro z hz
    apply primitive_principal_saturated red pn ker hu
    rw [←mul_assoc,←prod]
    exact Ideal.mul_mem_mul hx hz
  have h' : (Ideal.span {x} * J)*I ≤ Ideal.span {u}*I := Ideal.mul_mono_left h
  rw [mul_assoc, mul_comm J I, prod, mul_comm (Ideal.span {x})] at h'
  have nz : u ≠ 0 := fun E => hu (by simp [E])
  exact (Ideal.span_singleton_le_iff_mem I).mp ((Ideal.span_singleton_mul_right_mono nz).mp h')

variable {G : Type*} [CommRing G] [Algebra A G] [loc : IsLocalization (Submonoid.powers p) G]

include loc

/-- Pull a companion-certified ideal back from the generic ring. -/
theorem contract_of_companion {I J : Ideal A} {u : A}
    (prod : I*J = Ideal.span {u}) (hu : red u ≠ 0) :
    (I.map (algebraMap A G)).comap (algebraMap A G) = I := by
  ext x
  rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers p)]
  constructor
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    induction n with
    | zero => simpa using h
    | succ n ih =>
      apply ih
      apply saturated_of_companion red pn ker prod hu
      simpa only [pow_succ', mul_assoc] using h
  · intro hx
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    simpa using hx

/-- From equality of the generic cross-multiplied ideals, first contract
them, then compare their reductions. The primitive companions permit
cancellation on the special fibre without assuming a divisor specialization
theorem. -/
theorem associated_reduction_of_relation {I I' J J' : Ideal A} {a b u v : A}
    (NI : I*I' = Ideal.span {u}) (NJ : J*J' = Ideal.span {v})
    (hu : red u ≠ 0) (hv : red v ≠ 0) (ha : red a ≠ 0) (hb : red b ≠ 0)
    (balance : I.map red = J.map red)
    (generic : (Ideal.span {a} * I).map (algebraMap A G) =
      (Ideal.span {b} * J).map (algebraMap A G)) :
    Associated (red a) (red b) := by
  have pa : (Ideal.span {a} * I) * I' = Ideal.span {a*u} := by
    rw [mul_assoc, NI, Ideal.span_singleton_mul_span_singleton]
  have pb : (Ideal.span {b} * J) * J' = Ideal.span {b*v} := by
    rw [mul_assoc, NJ, Ideal.span_singleton_mul_span_singleton]
  have A := contract_of_companion (G := G) red pn ker pa (by rw [map_mul]; exact mul_ne_zero ha hu)
  have B := contract_of_companion (G := G) red pn ker pb (by rw [map_mul]; exact mul_ne_zero hb hv)
  have integral : Ideal.span {a} * I = Ideal.span {b} * J := by rw [←A,←B,generic]
  have special := congrArg (Ideal.map red) integral
  simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, ←balance] at special
  have prod := congrArg (Ideal.map red) NI
  simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton] at prod
  have add := congrArg (fun K : Ideal S => K * I'.map red) special
  simp only [mul_assoc, prod] at add
  exact (Ideal.span_singleton_eq_span_singleton).mp
    ((Ideal.span_singleton_mul_left_inj hu).mp add)

#print axioms primitive_principal_saturated
#print axioms contract_of_companion
#print axioms associated_reduction_of_relation

end
end MagicSquareCenter.MixedAbelSpecialization

