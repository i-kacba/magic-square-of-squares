import MagicSquareResearch.EFESaturatedAxes
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Set.Finite.Lattice

namespace ThreePrimeResidual.EFEPhaseFibers
open EFEFullPrime

abbrev K := FractionRing G
abbrev emb : G →+* K := algebraMap G K
noncomputable def phase (a : G) : K := emb (a^2) / emb ((star a)^2)

theorem emb_ne {a : G} (h : a≠0) : emb a≠0 :=
  fun hc => h ((IsFractionRing.injective G K) (by simpa using hc))
theorem generator_ne {p : ℕ} (hp : p.Prime) {a : G} (na : normZ a=p) : a≠0 := by
  rintro rfl
  have := hp.pos
  simp [normZ] at na
  omega

theorem norm_of_phase_eq {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (po : p%2=1)
    {a c : G} (na : normZ a=p) (nc : normZ c=r) (eq : phase a=phase c) : p=r := by
  by_contra pr
  have non (w : G) (hw : w≠0) : emb ((star w)^2)≠0 :=
    emb_ne (pow_ne_zero _ (by simpa using hw))
  have cross := (div_eq_div_iff (non a (generator_ne hp na)) (non c (generator_ne hr nc))).mp eq
  rw [←map_mul,←map_mul] at cross
  have h := (IsFractionRing.injective G K) cross
  apply EFESaturatedAxes.no_conjugate_alignment hp hr pr po na (by simpa only [normZ_star] using nc : normZ (star c)=r)
  exact Or.inl (by simpa [star_pow,star_mul,mul_pow,mul_comm] using h)

def primeFiber (x : K) := {a : G | phase a=x ∧ ∃ p : ℕ, p.Prime ∧ p%2=1 ∧ normZ a=p}

private theorem finite_norm (p : ℕ) : {a : G | normZ a=p}.Finite := by
  let I := Set.Icc (-(p:ℤ)) (p:ℤ)
  have HI : I.Finite := Set.finite_Icc _ _
  apply ((HI.prod HI).image (fun xy : ℤ × ℤ => (⟨xy.1,xy.2⟩ : G))).subset
  intro a ha
  change a.re^2+a.im^2=(p:ℤ) at ha
  have bounds (x y : ℤ) (hh : x^2+y^2=(p:ℤ)) : x ∈ I := by
    change -(p:ℤ) ≤ x ∧ x ≤ p
    have h1 : x ≤ x^2 := by
      by_cases h : x≤0
      · nlinarith [sq_nonneg x]
      · have : 1≤x := by omega
        nlinarith [mul_nonneg (show 0≤x by omega) (show 0≤x-1 by omega)]
    have h2 : -x ≤ x^2 := by
      by_cases h : x≥0
      · nlinarith [sq_nonneg x]
      · have : x≤ -1 := by omega
        nlinarith [mul_nonneg (show 0≤ -x by omega) (show 0≤ -x-1 by omega)]
    constructor <;> nlinarith [sq_nonneg y]
  exact ⟨(a.re,a.im),⟨bounds a.re a.im ha,bounds a.im a.re (by linarith only [ha])⟩,rfl⟩

theorem finite_primeFiber (x : K) : (primeFiber x).Finite := by
  rcases (primeFiber x).eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h]; exact Set.finite_empty
  obtain ⟨phasea,p,hp,po,na⟩ := ha
  apply (finite_norm p).subset
  rintro c ⟨phasec,r,hr,_,nc⟩
  have pr := norm_of_phase_eq hp hr po na nc (phasea.trans phasec.symm)
  change normZ c = (p:ℤ)
  simpa only [pr] using nc

/-- Root candidates at two fixed generators; the finite test depends only on
the generators and pattern. -/
def rootsFor (P : Pattern) (a c : G) : Set ℕ :=
  (fun q : ℕ => (normZ a).toNat^2*q*(normZ c).toNat) ''
    ((fun q : ℕ => q^4) ⁻¹' (↑(candidates P a c) : Set ℕ))

theorem finite_rootsFor (P : Pattern) (a c : G) : (rootsFor P a c).Finite := by
  exact (((candidates P a c).finite_toSet).preimage
    (Nat.pow_left_injective (by decide : 4≠0)).injOn).image _

def centers (P : Pattern) (T : Set (K × K)) :=
  {e : ℕ | ∃ (p q r : ℕ) (a b c : G), p.Prime ∧ q.Prime ∧ r.Prime ∧
    p%2=1 ∧ q%2=1 ∧ r%2=1 ∧ normZ a=p ∧ normZ b=q ∧ normZ c=r ∧
    (phase a,phase c)∈T ∧ e=p^2*q*r ∧
    (let d := fun j => offset (EFEFullPrime.column P a b c j)
     Layout (d 0) (d 1) (d 2) (d 3))}

theorem finite_centers (P : Pattern) {T : Set (K × K)} (fin : T.Finite) :
    (centers P T).Finite := by
  let roots (z : K × K) := ⋃ ac ∈ (primeFiber z.1 ×ˢ primeFiber z.2),
    rootsFor P ac.1 ac.2
  have finiteAt (z : K × K) : (roots z).Finite :=
    ((finite_primeFiber z.1).prod (finite_primeFiber z.2)).biUnion
      (fun ac _ => finite_rootsFor P ac.1 ac.2)
  apply (fin.biUnion (fun z _ => finiteAt z)).subset
  rintro e ⟨p,q,r,a,b,c,hp,hq,hr,po,qo,ro,na,nb,nc,hT,he,hL⟩
  refine Set.mem_iUnion₂.mpr ⟨(phase a,phase c),hT,?_⟩
  refine Set.mem_iUnion₂.mpr ⟨(a,c),⟨⟨rfl,p,hp,po,na⟩,⟨rfl,r,hr,ro,nc⟩⟩,?_⟩
  have ao : Odd (normZ a) := by rw [na,Int.odd_iff]; exact_mod_cast po
  have co : Odd (normZ c) := by rw [nc,Int.odd_iff]; exact_mod_cast ro
  exact ⟨q,candidate_of_layout hq qo P nb ao co hL,by simp [he,na,nc]⟩

#print axioms norm_of_phase_eq
#print axioms finite_primeFiber
#print axioms finite_centers
end ThreePrimeResidual.EFEPhaseFibers
