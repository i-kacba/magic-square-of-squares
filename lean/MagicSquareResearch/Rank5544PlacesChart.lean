import MagicSquareResearch.Rank5544BridgeTriples
import MagicSquareResearch.Rank5544PlacesMixed

/-! A common integral chart for A and AB and an auxiliary partner with support 7, 11. -/
namespace MagicSquareRank5544.Translated
open MagicSquareCorner5544
open MagicSquareRank5544

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def original (ab : Bool) : Fin 3 → ℤ := if ab then classAB else classA
def partner : Fin 3 → ℤ := ![77,-1,-77]
def delta (ab : Bool) : Fin 3 → ℤ :=
  ![11*original ab 0,original ab 1/11,original ab 2/11]
def root (i : Fin 3) : ℤ := roots i/11
def C (ab : Bool) (i : Fin 3) : Fin 3 → ℤ :=
  ![root (i+1)-root (i+2),delta ab (i+1),-delta ab (i+2)]
def oldPoint (ab : Bool) (i : Fin 3) : Fin 3 → ℤ :=
  if ab then (![![252,2438879,-27415043],![-12,-209525,-79475],![12,18491,1681]] : Fin 3 → Fin 3 → ℤ) i
  else tangentPoints i
def U (ab : Bool) (i : Fin 3) : Fin 3 → ℤ :=
  ![oldPoint ab i 0,oldPoint ab i 1/(if i+1=0 then 11 else 1),
    oldPoint ab i 2/(if i+2=0 then 11 else 1)]
def L (ab : Bool) (t : ℤ) (z : Fin 3 → ℤ) (i : Fin 3) :=
  polar (C ab i) (U ab i) (projection t z i)
def placeProduct (ab : Bool) (p : ℕ) (t : ℤ) (z : Fin 3 → ℤ) :=
  ∏ i : Fin 3, hilbertFormula p (L ab t z i) (partner i)

structure Chart (ab : Bool) (t : ℤ) (z : Fin 3 → ℤ) : Prop where
  nonzero : t≠0
  cop : IsCoprime (11*z 0) t
  equal (i j : Fin 3) : delta ab i*z i^2+root i*t^2 = delta ab j*z j^2+root j*t^2

theorem chart_of_global {ab : Bool} (point : GlobalPoint (original ab)) :
    ∃ t z, Chart ab t z := by
  obtain ⟨t,z,tn,cp,_,h⟩ := point
  have eq := h.2.2
  have h11 : (z 0 : ZMod 11)=0 := by
    have hh := congrArg (fun n : ℤ => (n:ZMod 11)) eq
    push_cast at hh
    have rt0 : (roots 0:ZMod 11)=0 := by decide
    have rt1 : (roots 1:ZMod 11)=0 := by decide
    have d1 := (by decide +kernel : ∀ b, (original b 1:ZMod 11)=0) ab
    have d0 := (by decide +kernel : ∀ b, (original b 0:ZMod 11)≠0) ab
    simpa [rt0,rt1,d1,d0] using hh
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h11
  let w : Fin 3 → ℤ := ![v,z 1,z 2]
  have eax (i j : Fin 3) : original ab i*z i^2+roots i*t^2=original ab j*z j^2+roots j*t^2 := by
    obtain ⟨h0,h1,h2⟩ := h
    have cases3 : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 := by decide +kernel
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> linarith only [h0,h1,h2]
  have changeChart (i : Fin 3) :
      11*(delta ab i*w i^2+root i*t^2)=original ab i*z i^2+roots i*t^2 := by
    have rf : ∀ j, 11*root j=roots j := by decide +kernel
    have df : ∀ b i, 11*delta b i=original b i*(if i=0 then 11 else 1)^2 := by decide +kernel
    rw [mul_add,← mul_assoc,← mul_assoc,rf,df]
    fin_cases i <;> simp [w,hv] <;> ring
  refine ⟨t,w,tn,?_,?_⟩
  · change IsCoprime (11*v) t
    simpa [hv] using cp
  · intro i j
    linarith only [changeChart i,changeChart j,eax i j]

theorem fixed : ∀ ab i, quad (C ab i) (U ab i)=0 ∧
    Nat.gcd ((U ab i 0).natAbs) (Nat.gcd ((U ab i 1).natAbs) ((U ab i 2).natAbs))=1 ∧
    (∀ j, (C ab i j).natAbs ∣ bad.prod ^ 16) ∧ (delta ab i).natAbs ∣ bad.prod ^ 16 := by
  decide +kernel

theorem conic {ab t z} (h : Chart ab t z) (i : Fin 3) :
    quad (C ab i) (projection t z i)=0 := by
  change (root (i+1)-root (i+2))*t^2+delta ab (i+1)*z (i+1)^2+(-delta ab (i+2))*z (i+2)^2=0
  linear_combination h.equal (i+1) (i+2)

theorem tangent_ne {ab t z} (h : Chart ab t z) (i : Fin 3) : L ab t z i ≠ 0 := by
  intro zl
  let c := C ab i
  let u := U ab i
  let v := projection t z i
  have P := (fixed ab i).1
  have Q := conic h i
  change quad c u=0 at P
  change quad c v=0 at Q
  change polar c u v=0 at zl
  have eq : polar c u v*(polar c u v-2*c 2*u 2*v 2) = -(c 0*c 1)*(u 0*v 1-u 1*v 0)^2 := by
    unfold polar
    unfold quad at P Q
    linear_combination (c 0*v 0^2+c 1*v 1^2)*P-c 2*u 2^2*Q
  rw [zl,zero_mul] at eq
  have cn : c 0*c 1 ≠ 0 := (by decide +kernel : ∀ b j, C b j 0*C b j 1≠0) ab i
  have zz := (mul_eq_zero.mp eq.symm).resolve_left (neg_ne_zero.mpr cn)
  have et := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zz)
  let j := i+1
  change u 0*z j=u 1*t at et
  let N := delta ab i*(delta ab j*(u 1)^2+(root j-root i)*(u 0)^2)
  have id : (delta ab i*u 0*z i)^2 = N*t^2 := by
    dsimp [N]
    have eq2 := congrArg (fun n : ℤ => n^2) et
    change (u 0*z j)^2=(u 1*t)^2 at eq2
    linear_combination delta ab i*(u 0)^2*h.equal i j + delta ab i*delta ab j*eq2
  have rat : IsSquare (N:ℚ) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨((delta ab i*u 0*z i:ℤ):ℚ)/(t:ℚ),?_⟩
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 2 (by exact_mod_cast h.nonzero : (t:ℚ)≠0))).mpr
    exact_mod_cast id.symm
  have non : ∀ b j, ¬IsSquare (delta b j*(delta b (j+1)*(U b j 1)^2+
      (root (j+1)-root j)*(U b j 0)^2)) := by decide +kernel
  exact non ab i (Rat.isSquare_intCast_iff.mp rat)

theorem pair_primitive {ab t z} (h : Chart ab t z) {p : ℕ} (hp : p.Prime) :
    (t:ZMod p)≠0 ∨ (z 0:ZMod p)≠0 := by
  rcases primitive_pair hp h.cop with ht|hz
  · exact Or.inl ht
  · right
    intro ez
    exact hz (by push_cast; simp [ez])

private theorem outsideUnit {p : ℕ} (hp : p.Prime) (hb : p∉bad) {v : ℤ}
    (dvd : v.natAbs ∣ bad.prod^16) : (v:ZMod p)≠0 := by
  intro zero
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp zero
  have hh : p ∣ v.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
  have div := hp.dvd_of_dvd_pow (hh.trans dvd)
  exact hb (mem_list_primes_of_dvd_prod hp.prime
    (fun q hq => ((by decide +kernel : ∀ q ∈ bad, Nat.Prime q) q hq).prime) div)

theorem good {ab t z} (h : Chart ab t z) {p : ℕ} (hp : p.Prime) (hb : p∉bad) :
    placeProduct ab p t z=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold placeProduct
  apply Finset.prod_eq_one
  intro i _
  have primitive : PrimitiveAt p (projection t z i) := by
    by_cases ht : (t:ZMod p)≠0
    · exact ⟨0,ht⟩
    have hz := (pair_primitive h hp).resolve_left ht
    have tz := not_ne_iff.mp ht
    refine ⟨1,?_⟩
    change (z (i+1):ZMod p)≠0
    intro ez
    have eq := congrArg (fun n : ℤ => (n:ZMod p)) (h.equal 0 (i+1))
    push_cast at eq
    have hu := outsideUnit hp hb (fixed ab 0).2.2.2
    simp [tz,ez,hu,hz] at eq
  have pt : PrimitiveAt p (U ab i) := by
    by_contra! hh
    change ¬ (∃ j, (U ab i j:ZMod p)≠0) at hh
    have dv (j : Fin 3) : p ∣ (U ab i j).natAbs := by
      have ez : (U ab i j:ZMod p)=0 := by by_contra ne; exact hh ⟨j,ne⟩
      simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ez)
    have dd := Nat.dvd_gcd (dv 0) (Nat.dvd_gcd (dv 1) (dv 2))
    rw [(fixed ab i).2.1] at dd
    exact hp.not_dvd_one dd
  have odd : p ≠ 2 := fun eq => hb (eq ▸ (by decide : 2∈bad))
  have two := outsideUnit hp hb (v:=2) (by decide +kernel)
  have pk := outsideUnit hp hb ((by decide +kernel : ∀ j, (partner j).natAbs ∣ bad.prod^16) i)
  exact hilbert_even_unit odd (conic_even (by simpa using two) (fun j => outsideUnit hp hb ((fixed ab i).2.2.1 j))
    (fixed ab i).1 (conic h i) pt primitive (tangent_ne h i)) pk

theorem trivial_bad {ab : Bool} {p : ℕ} (mem : p∈([13,17,41,61,73,113,769] : List ℕ)) (t : ℤ) (z : Fin 3 → ℤ) :
    placeProduct ab p t z=1 := by
  have tab : ∀ p ∈ ([13,17,41,61,73,113,769] : List ℕ), p≠2 ∧ ∀ i, squareUnitTest p (partner i) := by decide +kernel
  exact Finset.prod_eq_one (fun i _ => squareUnitSymbol (tab p mem).1 ((tab p mem).2 i) _)

#print axioms chart_of_global
#print axioms tangent_ne
#print axioms good
#print axioms trivial_bad
end MagicSquareRank5544.Translated

