import MagicSquareResearch.Edge01MordellWeilWeakIdeals

/-! A finite ideal-class and parity label for rational square classes over number fields. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil.Weak

open IsDedekindDomain NumberField FractionalIdeal Edge01SelmerImage
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
open scoped NumberField nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "FI" => FractionalIdeal R⁰ K
local notation "Pr" => HeightOneSpectrum R
local notation "princ" => toPrincipalIdeal R K

def integerRep (c : SquareClasses K) : R := (integral_rep c).choose
theorem rep_nonzero (c : SquareClasses K) : algebraMap R K (integerRep c)≠0 :=
  (integral_rep c).choose_spec.choose
def repUnit (c : SquareClasses K) : Kˣ := Units.mk0 _ (rep_nonzero c)
theorem rep_class (c : SquareClasses K) :
    QuotientGroup.mk' (powMonoidHom (α:=Kˣ) 2).range (repUnit c)=c :=
  (integral_rep c).choose_spec.choose_spec

def parity (c : SquareClasses K) (v : Pr) : ℤ := count K v (princ (repUnit c)) % 2

/-- Bad-prime parity and the class of the half-ideal; equal labels leave at most unit ambiguity. -/
def label (S : Set Pr) (c : SquareClasses K) :
    (S → Bool) × (FIˣ ⧸ (toPrincipalIdeal R K).range) :=
  (fun v => decide (parity c v=1),QuotientGroup.mk' _ (halfIdeal (princ (repUnit c))))

theorem fiber_unit {S : Set Pr} {c d : SquareClasses K} (same : label S c=label S d)
    (supportC : ∀ v ∉ S, parity c v=0) (supportD : ∀ v ∉ S, parity d v=0) :
    ∃ u : SquareClasses R, unitSquareClass u*d=c := by
  classical
  let x := repUnit c
  let y := repUnit d
  let I := princ x
  let J := princ y
  have P : parityIdeal I=parityIdeal J := by
    apply Units.ext
    apply finprod_congr
    intro v
    congr 1
    change parity c v=parity d v
    by_cases h : v∈S
    · have hbit := congrFun (congrArg Prod.fst same) ⟨v,h⟩
      change decide (parity c v=1)=decide (parity d v=1) at hbit
      have iff := decide_eq_decide.mp hbit
      unfold parity at *
      omega
    · rw [supportC _ h,supportD _ h]
  have C := congrArg Prod.snd same
  obtain ⟨z,hz⟩ := QuotientGroup.eq_iff_div_mem.mp C
  change princ z=halfIdeal I/halfIdeal J at hz
  have eq : princ (x/y/z^2)=1 := by
    rw [map_div,map_div,map_pow,hz]
    change I/J/(halfIdeal I/halfIdeal J)^2=1
    calc
      _ = ((halfIdeal I)^2*parityIdeal I)/((halfIdeal J)^2*parityIdeal J)/
            (halfIdeal I/halfIdeal J)^2 := by
        conv_lhs => lhs; rw [split_ideal I,split_ideal J]
      _ = 1 := by rw [P,mul_div_mul_right_eq_div,div_pow,div_self']
  obtain ⟨u,hu⟩ := principal_one eq
  refine ⟨QuotientGroup.mk' _ u,?_⟩
  let q := QuotientGroup.mk' (powMonoidHom (α:=Kˣ) 2).range
  change q (Units.map (algebraMap R K).toMonoidHom u)*d=c
  rw [hu,map_div,map_div]
  have z0 : q (z^2)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩
  rw [z0,_root_.div_one,show q x=c from rep_class c,show q y=d from rep_class d,div_mul_cancel]

theorem finite_supported (S : Set Pr) (hS : S.Finite) :
    {c : SquareClasses K | ∀ v ∉ S, parity c v=0}.Finite := by
  classical
  let _ : Finite S := hS.to_subtype
  let _ : Finite (FIˣ ⧸ (toPrincipalIdeal R K).range) := Finite.of_equiv (ClassGroup R) (ClassGroup.equiv K).toEquiv
  let _ : Finite (SquareClasses R) := finite_unit_classes
  apply Set.Finite.of_finite_fibers (label S) (Set.toFinite _)
  rintro _ ⟨d,hd,rfl⟩
  refine (Set.finite_range (fun u : SquareClasses R => unitSquareClass u*d)).subset ?_
  rintro c ⟨hc,he⟩
  exact fiber_unit (Set.mem_singleton_iff.mp he) hc hd

end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil.Weak
