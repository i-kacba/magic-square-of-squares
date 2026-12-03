import MagicSquareResearch.WitnessAdmissible
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Rat.Lemmas

/-! Two split elliptic curves attached to a normalized magic-square slope. -/

namespace MagicSquareSlope

open MagicSquareCenter MagicSquares.Witness

/-- All three factors defining the ordinate are integral squares. -/
def squareTriple (u v x : ℤ) : Prop :=
  IsSquare x ∧ IsSquare (x+u) ∧ IsSquare (x+v)

theorem normalized_slope_points {e : ℕ} (h : AdmissibleCenter e) :
    ∃ (g A C : ℕ), 0 < g ∧ 0 < A ∧ 0 < C ∧ A.Coprime C ∧ A ≠ C ∧
      let a : ℤ := (g:ℤ)*A
      let b : ℤ := (g:ℤ)*(A+C)
      let m : ℤ := (e:ℤ)^2
      squareTriple a b m ∧ squareTriple (a+b) (2*a-b) (m-a) := by
  obtain ⟨a,b,ha,hab,hcol,oa,ob,_,od⟩ := normalized_quartet_of_admissible h
  let c := b-a
  let g := a.gcd c
  have hc : 0 < c := Nat.sub_pos_of_lt hab
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have ea : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ec : g*(c/g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have eac : a+c = b := by dsimp [c]; omega
  refine ⟨g,a/g,c/g,hg,?_,?_,Nat.coprime_div_gcd_div_gcd hg,?_,?_⟩
  · by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at ea
    omega
  · by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at ec
    omega
  · intro eq
    rw [eq,ec] at ea
    omega
  · have xa : (g:ℤ)*(a/g:ℕ) = a := by exact_mod_cast ea
    have xb : (g:ℤ)*((a/g:ℕ)+(c/g:ℕ)) = b := by
      rw [mul_add, xa, show (g:ℤ)*(c/g:ℕ) = c by exact_mod_cast ec]
      exact_mod_cast eac
    dsimp only
    rw [xa,xb]
    obtain ⟨ap,am,hap,ham⟩ := oa
    obtain ⟨bp,_,hbp,_⟩ := ob
    obtain ⟨_,dm,_,hdm⟩ := od
    rw [Nat.cast_sub hab.le] at hdm
    refine ⟨⟨⟨e,by ring⟩,⟨ap,by linear_combination -hap⟩,⟨bp,by linear_combination -hbp⟩⟩,
      ⟨⟨am,by linear_combination -ham⟩,⟨bp,by linear_combination -hbp⟩,⟨dm,by linear_combination -hdm⟩⟩⟩

def model (u v : ℚ) : WeierstrassCurve ℚ := ⟨0,u+v,0,u*v,0⟩

theorem model_invariants (u v : ℚ) :
    (model u v).c₄ = 16*(u^2-u*v+v^2) ∧
    (model u v).Δ = 16*(u*v*(u-v))^2 := by
  constructor <;> simp [model,WeierstrassCurve.c₄,WeierstrassCurve.Δ,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈] <;> ring

theorem model_j (u v : ℚ) [(model u v).IsElliptic] :
    (model u v).j = (model u v).c₄^3/(model u v).Δ := by
  rw [WeierstrassCurve.j,Units.val_inv_eq_inv_val,WeierstrassCurve.coe_Δ',div_eq_mul_inv,mul_comm]

def qForm {R : Type*} [CommRing R] (A C : R) := A^2+A*C+C^2
def dOne {R : Type*} [CommRing R] (A C : R) := A*C*(A+C)
def dTwo {R : Type*} [CommRing R] (A C : R) := (2*A+C)*(A-C)*(A+2*C)

theorem discriminant_relation {R : Type*} [CommRing R] (A C : R) :
    4*(qForm A C)^3 = 27*(dOne A C)^2 + (dTwo A C)^2 := by
  unfold qForm dOne dTwo
  ring

def jOne (A C : ℚ) : ℚ := 256*(qForm A C)^3/(dOne A C)^2
def jTwo (A C : ℚ) : ℚ := 6912*(qForm A C)^3/(dTwo A C)^2

theorem slope_j_invariants (g A C : ℚ) (hg : g ≠ 0)
    (h₁ : dOne A C ≠ 0) (h₂ : dTwo A C ≠ 0) :
    let E := model (g*A) (g*(A+C))
    let F := model (g*(2*A+C)) (g*(A-C))
    E.c₄^3/E.Δ = jOne A C ∧ F.c₄^3/F.Δ = jTwo A C ∧
    (jOne A C-1728)*(jTwo A C-1728) = 1728^2 := by
  dsimp only
  constructor
  · rw [(model_invariants ..).1,(model_invariants ..).2]
    unfold jOne
    rw [show 16*(g*A*(g*(A+C))*(g*A-g*(A+C)))^2 = 16*g^6*(dOne A C)^2 by
      unfold dOne; ring]
    field_simp [hg,h₁]
    unfold qForm
    ring
  constructor
  · rw [(model_invariants ..).1,(model_invariants ..).2]
    unfold jTwo
    rw [show 16*(g*(2*A+C)*(g*(A-C))*(g*(2*A+C)-g*(A-C)))^2 =
      16*g^6*(dTwo A C)^2 by unfold dTwo; ring]
    field_simp [hg,h₂]
    unfold qForm
    ring
  · unfold jOne jTwo
    field_simp [h₁,h₂]
    unfold qForm dOne dTwo
    ring

private theorem residue_cases {A C p : ℕ} (cop : A.Coprime C) (hp : p.Prime)
    (h : p ∣ A*C*(A+C)) :
    let x := (A : ZMod p)
    let y := (C : ZMod p)
    (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0) ∨ (x+y = 0 ∧ x ≠ 0) := by
  dsimp only
  have nc (a : (A:ZMod p) = 0) (b : (C:ZMod p) = 0) : False := by
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp a)
      ((ZMod.natCast_eq_zero_iff ..).mp b)
    rw [cop.gcd_eq_one] at d
    exact hp.not_dvd_one d
  rcases hp.dvd_mul.mp h with ac | s
  · rcases hp.dvd_mul.mp ac with a | b
    · have a' := (ZMod.natCast_eq_zero_iff ..).mpr a
      exact Or.inl ⟨a', nc a'⟩
    · have b' := (ZMod.natCast_eq_zero_iff ..).mpr b
      exact Or.inr (Or.inl ⟨b', fun a' => nc a' b'⟩)
  · have eq : (A:ZMod p)+C = 0 := by
      simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff ..).mpr s
    exact Or.inr (Or.inr ⟨eq, fun a => nc a (by simpa [a] using eq)⟩)

theorem slope_forms_coprime {A C : ℕ} (cop : A.Coprime C) :
    (A^2+A*C+C^2).Coprime (A*C*(A+C)) := by
  apply Nat.coprime_of_dvd'
  intro p hp hq hd
  let _ : Fact p.Prime := ⟨hp⟩
  have eq := (ZMod.natCast_eq_zero_iff ..).mpr hq
  push_cast at eq
  exfalso
  rcases residue_cases cop hp hd with ⟨a,h⟩ | ⟨c,h⟩ | ⟨s,h⟩
  · simp [a,h] at eq
  · simp [c,h] at eq
  · have cy : (C:ZMod p) = -A := by linear_combination s
    rw [cy] at eq
    exact (pow_ne_zero 2 h) (by linear_combination eq)

theorem slope_den_formula {A C : ℕ} (ha : 0<A) (hc : 0<C) (cop : A.Coprime C) :
    (jOne A C).den = (A*C*(A+C))^2 / Nat.gcd 256 ((A*C*(A+C))^2) := by
  let D := A*C*(A+C)
  let Q := A^2+A*C+C^2
  have hD : 0 < D := by dsimp [D]; positivity
  have cp : (Q^3).Coprime (D^2) := ((slope_forms_coprime cop).pow_left 3).pow_right 2
  change (jOne A C).den = D^2 / Nat.gcd 256 (D^2)
  have eq : jOne A C = Rat.divInt ((256*Q^3 : ℕ) : ℤ) ((D^2 : ℕ) : ℤ) := by
    simp [jOne,qForm,dOne,Rat.divInt_eq_div,D,Q]
  rw [eq,Rat.divInt_ofNat,Rat.den_mkRat,if_neg (by positivity)]
  simp only [Int.natAbs_natCast]
  rw [Nat.gcd_comm (D^2),Nat.mul_comm 256,Nat.Coprime.gcd_mul_left_cancel _ cp]

theorem slope_denominator_height {A C : ℕ} (ha : 0<A) (hc : 0<C) (cop : A.Coprime C) :
    (A+C)^2*(A+C-1)^2 ≤ 256*(jOne A C).den := by
  let D := A*C*(A+C)
  have den := slope_den_formula ha hc cop
  change (jOne A C).den = D^2 / Nat.gcd 256 (D^2) at den
  have dvd := Nat.gcd_dvd_right 256 (D^2)
  have k := Nat.div_mul_cancel dvd
  have bd := Nat.le_of_dvd (by decide : 0<256) (Nat.gcd_dvd_left 256 (D^2))
  have raw : D^2 ≤ 256*(jOne A C).den := by
    rw [den,mul_comm]
    calc
      D^2 = (D^2 / Nat.gcd 256 (D^2)) * Nat.gcd 256 (D^2) := k.symm
      _ ≤ _ := Nat.mul_le_mul_left _ bd
  have gap : A+C-1 ≤ A*C := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    simp only [Nat.succ_eq_add_one]
    have k : a+1+(c+1)-1 = a+c+1 := by omega
    rw [k]
    nlinarith
  apply le_trans ?_ raw
  dsimp [D]
  rw [mul_pow]
  simpa only [mul_comm] using Nat.mul_le_mul_right ((A+C)^2) (Nat.pow_le_pow_left gap 2)

private theorem odd_prime_of_slope {A C : ℕ} (ha : 0 < A) (hc : 0 < C)
    (cop : A.Coprime C) (hne : A ≠ C) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ A*C*(A+C) := by
  have takeFactor {n : ℕ} (hn : n ≠ 1) (ho : ¬2 ∣ n) (hd : n ∣ A*C*(A+C)) :
      ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ A*C*(A+C) := by
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    exact ⟨p,hp,fun eq => ho (eq ▸ pd),pd.trans hd⟩
  by_cases hs : 2 ∣ A+C
  · have hA : ¬2 ∣ A := by
      intro h
      have hC : 2 ∣ C := by omega
      have k := Nat.dvd_gcd h hC
      rw [cop.gcd_eq_one] at k
      omega
    by_cases h : A = 1
    · exact takeFactor (n := C) (by omega) (by omega)
        ((dvd_mul_left C A).trans (dvd_mul_right ..))
    · exact takeFactor h hA ((dvd_mul_right A C).trans (dvd_mul_right ..))
  · exact takeFactor (n := A+C) (by omega) hs (dvd_mul_left ..)

theorem slope_separating_prime {A C : ℕ} (ha : 0 < A) (hc : 0 < C)
    (cop : A.Coprime C) (hne : A ≠ C) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ (jOne A C).den ∧ ¬p ∣ (jTwo A C).den := by
  obtain ⟨p,hp,hodd,hd⟩ := odd_prime_of_slope ha hc cop hne
  let _ : Fact p.Prime := ⟨hp⟩
  have np2 : ¬p ∣ 2 := by
    intro k
    rcases (Nat.dvd_prime Nat.prime_two).mp k with h | h
    · exact hp.ne_one h
    · exact hodd h
  have two : (2 : ZMod p) ≠ 0 := by
    exact fun eq => np2 ((ZMod.natCast_eq_zero_iff 2 p).mp eq)
  have dn : dTwo (A:ZMod p) C ≠ 0 := by
    rcases residue_cases cop hp hd with ⟨a,c⟩ | ⟨c,a⟩ | ⟨s,a⟩
    · simp [dTwo,a,c,two]
    · simp [dTwo,c,a,two]
    · have cy : (C:ZMod p) = -A := by linear_combination s
      rw [cy,show dTwo (A:ZMod p) (-A) = -(2*(A:ZMod p)^3) by unfold dTwo; ring]
      exact neg_ne_zero.mpr (mul_ne_zero two (pow_ne_zero _ a))
  refine ⟨p,hp,hodd,?_,?_⟩
  · let D := A*C*(A+C)
    have hD : 0 < D := by dsimp [D]; positivity
    have nd : ¬p ∣ Nat.gcd 256 (D^2) := by
      intro k
      have r : p ∣ 2^8 := k.trans (Nat.gcd_dvd_left 256 (D^2))
      exact np2 (hp.dvd_of_dvd_pow r)
    have divides : p ∣ (D^2 / Nat.gcd 256 (D^2)) * Nat.gcd 256 (D^2) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
      exact hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [slope_den_formula ha hc cop]
    exact (hp.dvd_mul.mp divides).resolve_right nd
  · let n : ℤ := 6912*(qForm (A:ℤ) C)^3
    let d : ℤ := (dTwo (A:ℤ) C)^2
    have eq : jTwo A C = Rat.divInt n d := by
      simp [Rat.divInt_eq_div,jTwo,n,d,qForm,dTwo]
    rw [eq]
    intro k
    have r := (Int.natCast_dvd.mpr k).trans (Rat.den_dvd n d)
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr r
    have z' : (dTwo (A:ZMod p) C)^2 = 0 := by simpa [d,dTwo] using z
    exact pow_ne_zero _ dn z'

#print axioms slope_separating_prime
#print axioms slope_den_formula
#print axioms normalized_slope_points
#print axioms model_j
#print axioms slope_j_invariants
#print axioms slope_forms_coprime
#print axioms slope_denominator_height

end MagicSquareSlope
