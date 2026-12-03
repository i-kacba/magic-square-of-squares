import MagicSquareResearch.CircleAxis
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Restrictions at a prime of either hypotenuse from the two corner-square pairs. -/
namespace MagicSquareMutualHypotenuse
open MagicSquareCircleHeight MagicSquareCircleAxis

private theorem two_times_root_square {F : Type*} [Field F] {i : F} (h : i^2 = -1) :
    IsSquare (2*i) :=
  ⟨1+i, by linear_combination -h⟩

private theorem ratio_square {F : Type*} [Field F] {c d : F}
    (hc : c ≠ 0) (h : c^2+d^2=0) : (d/c)^2 = -1 := by
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ hc)).mpr
  linear_combination h

/-- At a zero hypotenuse residue the corner products identify the square
class of the other leg product with the square class of a root of minus one. -/
theorem square_classes {F : Type*} [Field F] {a b c d : F}
    (hc : c ≠ 0) (hd : d ≠ 0) (h : c^2+d^2=0)
    (sa : IsSquare (a*c)) (sb : IsSquare (b*d)) :
    IsSquare (a*b/(d/c)) ∧ IsSquare (2*a*b) := by
  have eq : (a*c)*(b*d)/d^2=a*b/(d/c) := by
    field_simp [hc,hd]
  have q : IsSquare (a*b/(d/c)) := eq ▸ (sa.mul sb).div (IsSquare.sq d)
  have f : (a*b/(d/c))*(2*(d/c))=2*a*b := by
    field_simp [hc,hd]
  exact ⟨q,f ▸ q.mul (two_times_root_square (ratio_square hc h))⟩

private theorem hyp_prime_data (S : Triangle) {p : ℕ} [Fact p.Prime] (h : p ∣ S.h) :
    (S.a:ZMod p)^2+(S.b:ZMod p)^2=0 ∧ (S.a:ZMod p) ≠ 0 ∧ (S.b:ZMod p) ≠ 0 := by
  have e : (S.h:ZMod p)=0 := (ZMod.natCast_eq_zero_iff S.h p).mpr h
  have c := congrArg (fun z : ℤ => (z:ZMod p)) S.circle
  push_cast at c
  have eq : (S.a:ZMod p)^2+(S.b:ZMod p)^2=0 := by simpa [e] using c
  have no (a : (S.a:ZMod p)=0) (b : (S.b:ZMod p)=0) : False :=
    S.primitive p Fact.out ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp a,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp b⟩
  refine ⟨eq,?_,?_⟩
  · intro a
    have b : (S.b:ZMod p)^2=0 := by simpa [a] using eq
    exact no a ((pow_eq_zero_iff two_ne_zero).mp b)
  · intro b
    have a : (S.a:ZMod p)^2=0 := by simpa [b] using eq
    exact no ((pow_eq_zero_iff two_ne_zero).mp a) b

theorem hypotenuse_prime_ne_two (S : Triangle) {p : ℕ} [Fact p.Prime] (h : p ∣ S.h) :
    p ≠ 2 := by
  rintro rfl
  have cop : Nat.Coprime S.a.natAbs S.b.natAbs := by
    apply Nat.coprime_of_dvd'
    intro q hq ha hb
    exact False.elim (S.primitive q hq ⟨Int.natCast_dvd.mpr ha,Int.natCast_dvd.mpr hb⟩)
  have tri : PythagoreanTriple S.a S.b S.h := by
    simpa [PythagoreanTriple,pow_two] using S.circle
  obtain ⟨_,ha,hb⟩ := hyp_prime_data S h
  rcases tri.even_odd_of_coprime cop.gcd_eq_one with x | x
  · exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.dvd_of_emod_eq_zero x.1))
  · exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.dvd_of_emod_eq_zero x.2))

private theorem two_unit {p : ℕ} [Fact p.Prime] (h : p ≠ 2) : (2:ZMod p) ≠ 0 := by
  intro e
  have prime : p.Prime := Fact.out
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
  exact h ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left prime.ne_one)

private theorem cast_square {p : ℕ} {a : ℤ} (h : IsSquare a) : IsSquare (a:ZMod p) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,by simp [hr]⟩

private theorem reduce_corner {p : ℕ} {m a c : ℤ} (h : (m:ZMod p)=0)
    (sq : IsSquare (m+a*c)) : IsSquare ((a:ZMod p)*(c:ZMod p)) := by
  have q := cast_square (p := p) sq
  push_cast at q
  simpa [h] using q

private theorem upgrade {p : ℕ} [Fact p.Prime] {m a c : ℤ} (hm : (p:ℤ)^2 ∣ m)
    (hc : ¬(p:ℤ) ∣ c) (sa : IsSquare (m+a*c)) (ha : (p:ℤ) ∣ a) :
    (p:ℤ)^2 ∣ a := by
  obtain ⟨r,hr⟩ := sa.exists_sq
  have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hm' : (p:ℤ) ∣ m := (dvd_pow_self _ two_ne_zero).trans hm
  have hd : (p:ℤ) ∣ r^2 := by rw [←hr]; exact dvd_add hm' (dvd_mul_of_dvd_left ha c)
  have hprod : (p:ℤ)^2 ∣ a*c := (dvd_add_right hm).mp
    (hr.symm ▸ pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow hd) 2)
  have cop : IsCoprime (p:ℤ) c := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun h => hc (Int.natCast_dvd.mpr h))
  exact cop.pow_left.dvd_of_dvd_mul_right hprod

/-- Conditions on the opposite triangle at a prime of the partner hypotenuse.
At a zero leg residue the product square test is automatic and the square
divisibility of that leg gives the additional condition. -/
def PrimeCondition (p : ℕ) (T : Triangle) : Prop :=
  IsSquare (2*(T.a:ZMod p)*(T.b:ZMod p)) ∧
  ((p:ℤ) ∣ T.a → (p:ℤ)^2 ∣ T.a) ∧
  ((p:ℤ) ∣ T.b → (p:ℤ)^2 ∣ T.b)

/-- Only the plus corner from each opposite pair is needed here. -/
theorem partner_prime (T S : Triangle) {p e : ℕ} (hp : p.Prime) (hk : p ∣ S.h)
    (he : e^2=T.h*S.h) (sa : IsSquare ((e:ℤ)^2+T.a*S.a))
    (sb : IsSquare ((e:ℤ)^2+T.b*S.b)) : PrimeCondition p T := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨eq,hc,hd⟩ := hyp_prime_data S hk
  have pe : p ∣ e := hp.dvd_of_dvd_pow (he.symm ▸ dvd_mul_of_dvd_right hk T.h)
  have e0 : (e:ZMod p)=0 := (ZMod.natCast_eq_zero_iff e p).mpr pe
  have m0 : (((e:ℤ)^2:ℤ):ZMod p)=0 := by simp [e0]
  have mdiv : (p:ℤ)^2 ∣ (e:ℤ)^2 := pow_dvd_pow_of_dvd (by exact_mod_cast pe) 2
  exact ⟨(square_classes hc hd eq (reduce_corner m0 sa) (reduce_corner m0 sb)).2,
    upgrade mdiv (fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h)) sa,
    upgrade mdiv (fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h)) sb⟩

theorem mutual_primes (T S : Triangle) {e : ℕ} (h : e^2=T.h*S.h)
    (sa : Pair ((e:ℤ)^2) (T.a*S.a)) (sb : Pair ((e:ℤ)^2) (T.b*S.b)) :
    (∀ p : ℕ, p.Prime → p ∣ S.h → PrimeCondition p T) ∧
    (∀ p : ℕ, p.Prime → p ∣ T.h → PrimeCondition p S) := by
  refine ⟨fun p hp hk => partner_prime T S hp hk h sa.1 sb.1,?_⟩
  intro p hp hk
  apply partner_prime S T hp hk (h.trans (Nat.mul_comm ..))
  · simpa only [mul_comm S.a T.a] using sa.1
  · simpa only [mul_comm S.b T.b] using sb.1

theorem character_one (T : Triangle) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h : PrimeCondition p T) (hu : ¬(p:ℤ) ∣ T.a*T.b) :
    legendreSym p (2*T.a*T.b)=1 := by
  have unit : ((T.a*T.b:ℤ):ZMod p) ≠ 0 :=
    fun e => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  have h0 : ((2*T.a*T.b:ℤ):ZMod p) ≠ 0 := by
    rw [mul_assoc,Int.cast_mul,Int.cast_ofNat]
    exact mul_ne_zero (two_unit hp) unit
  apply (legendreSym.eq_one_iff p h0).mpr
  simpa only [Int.cast_mul,Int.cast_ofNat] using h.1

theorem own_character (T : Triangle) {p : ℕ} [Fact p.Prime] (h : p ∣ T.h) :
    legendreSym p (2*T.a*T.b)=1 := by
  obtain ⟨eq,ha,hb⟩ := hyp_prime_data T h
  have h2 := two_unit (hypotenuse_prime_ne_two T h)
  have h0 : ((2*T.a*T.b:ℤ):ZMod p) ≠ 0 := by
    rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
    exact mul_ne_zero (mul_ne_zero h2 ha) hb
  apply (legendreSym.eq_one_iff p h0).mpr
  simpa only [Int.cast_mul,Int.cast_ofNat] using
    (square_classes (a := (T.a:ZMod p)) (b := (T.b:ZMod p)) ha hb eq
      (IsSquare.mul_self _) (IsSquare.mul_self _)).2

/-- A primitive hypotenuse prime is split in the Gaussian field. -/
theorem hypotenuse_prime_mod_four (S : Triangle) {p : ℕ} [Fact p.Prime] (h : p ∣ S.h) :
    p%4=1 := by
  obtain ⟨eq,hc,_⟩ := hyp_prime_data S h
  have sq : IsSquare (-1:ZMod p) := (isSquare_iff_exists_sq _).mpr ⟨_,(ratio_square hc eq).symm⟩
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp sq
  have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (hypotenuse_prime_ne_two S h))
  omega

private theorem axis_of_even_first (S : Triangle) (h : (2:ℤ) ∣ S.a) :
    Pair (S.h:ℤ) S.a ∧ Pair (2*(S.h:ℤ)) (2*S.b) := by
  rcases axis_classes S with he | ho
  · exact he
  · obtain ⟨r,hr⟩ := ho.2.1.exists_sq
    have hr2 : (2:ℤ) ∣ r^2 := by rw [←hr]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    have prime : Prime (2:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    have hr4 : (4:ℤ) ∣ 2*(S.h:ℤ)+2*S.a := by rw [hr]; exact pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow hr2) 2
    have ha4 : (4:ℤ) ∣ 2*S.a := by
      obtain ⟨u,hu⟩ := h
      exact ⟨u,by rw [hu]; ring⟩
    obtain ⟨v,hv⟩ := (dvd_add_left ha4).mp hr4
    have hd : (2:ℤ) ∣ (S.h:ℤ) := ⟨v,by omega⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (hypotenuse_prime_ne_two (p := 2) S (by exact_mod_cast hd) rfl).elim

/-- With the even leg in the partner's first position, the two square
tests separate into a square first coefficient and a square doubled second coefficient. -/
theorem oriented_prime (T S : Triangle) {p e : ℕ} (hp : p.Prime) (hk : p ∣ S.h)
    (even : (2:ℤ) ∣ S.a) (he : e^2=T.h*S.h)
    (sa : IsSquare ((e:ℤ)^2+T.a*S.a)) (sb : IsSquare ((e:ℤ)^2+T.b*S.b)) :
    IsSquare (T.a:ZMod p) ∧ IsSquare (2*(T.b:ZMod p)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,hc,hd⟩ := hyp_prime_data S hk
  obtain ⟨ac,bc⟩ := axis_of_even_first S even
  have k0 : (S.h:ZMod p)=0 := (ZMod.natCast_eq_zero_iff S.h p).mpr hk
  have sc := cast_square (p := p) ac.1
  have sd := cast_square (p := p) bc.1
  push_cast at sc sd
  have sc' : IsSquare (S.a:ZMod p) := by simpa [k0] using sc
  have sd' : IsSquare (2*(S.b:ZMod p)) := by simpa [k0] using sd
  have pe : p ∣ e := hp.dvd_of_dvd_pow (he.symm ▸ dvd_mul_of_dvd_right hk T.h)
  have e0 : (e:ZMod p)=0 := (ZMod.natCast_eq_zero_iff e p).mpr pe
  have m0 : (((e:ℤ)^2:ℤ):ZMod p)=0 := by simp [e0]
  have qa := reduce_corner m0 sa
  have qb := reduce_corner m0 sb
  have id : ((T.b:ZMod p)*S.b)*(2*(S.b:ZMod p))=(2*(T.b:ZMod p))*(S.b:ZMod p)^2 := by ring
  have q : IsSquare ((2*(T.b:ZMod p))*(S.b:ZMod p)^2) := id ▸ qb.mul sd'
  exact ⟨by simpa [hc] using qa.div sc',
    by simpa [pow_ne_zero 2 hd] using q.div (IsSquare.sq (S.b:ZMod p))⟩

#print axioms square_classes
#print axioms partner_prime
#print axioms mutual_primes
#print axioms character_one
#print axioms own_character
#print axioms hypotenuse_prime_mod_four
#print axioms oriented_prime

end MagicSquareMutualHypotenuse
