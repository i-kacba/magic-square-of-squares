import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-! A split component at the square of a Gaussian prime's rational norm. -/
namespace ThreePrimeResidual
open GaussianInt

abbrev G := GaussianInt
def normZ (z : G) : ℤ := z.re^2 + z.im^2

theorem normZ_eq (z : G) : normZ z = z.norm := by
  change z.re^2 + z.im^2 = z.re*z.re - (-1)*z.im*z.im
  ring

theorem normZ_mul (a b : G) : normZ (a*b) = normZ a * normZ b := by
  simp [normZ_eq]
theorem normZ_pow (a : G) (n : ℕ) : normZ (a^n) = normZ a ^ n := by
  induction n with
  | zero => simp [normZ_eq]
  | succ n ih => rw [pow_succ,normZ_mul,ih,pow_succ]
theorem normZ_star (a : G) : normZ (star a) = normZ a := by
  change a.re^2+(-a.im)^2=_
  simp [normZ]

def PM {R : Type*} [Neg R] (x y : R) : Prop := x=y ∨ x= -y

theorem intUnit {s : ℕ} (hs : s.Prime) {a : ℤ} (ha : ¬(s:ℤ) ∣ a) :
    IsUnit (a : ZMod (s^2)) := by
  have hn : ¬s ∣ a.natAbs := by
    intro h
    apply ha
    apply Int.natAbs_dvd_natAbs.mp
    simpa using h
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (by decide) (a:=a.natAbs)).2 hn
  cases a with
  | ofNat a => simpa using hu
  | negSucc a => simpa [add_comm] using hu.neg

private theorem coords {s : ℕ} (hs : s.Prime) {z : G} (hz : normZ z = (s:ℤ)) :
    ¬(s:ℤ) ∣ z.re ∧ ¬(s:ℤ) ∣ z.im := by
  have prime : Prime (s:ℤ) := Nat.prime_iff_prime_int.mp hs
  have eqn : z.re^2+z.im^2=(s:ℤ) := hz
  have impossible (a b : ℤ) (e : a^2+b^2=(s:ℤ)) (ha : (s:ℤ) ∣ a) : False := by
    have hb2 : (s:ℤ) ∣ b^2 := by rw [←sub_eq_of_eq_add' e.symm]; exact dvd_sub (dvd_refl _) (ha.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
    have hb := prime.dvd_of_dvd_pow hb2
    have big : (s:ℤ)^2 ∣ (s:ℤ) := by simpa only [e] using dvd_add (pow_dvd_pow_of_dvd ha 2) (pow_dvd_pow_of_dvd hb 2)
    have H := Int.le_of_dvd (show (0:ℤ)<s by exact_mod_cast hs.pos) big
    have S : (2:ℤ)≤s := by exact_mod_cast hs.two_le
    nlinarith
  exact ⟨impossible z.re z.im eqn,impossible z.im z.re (by linarith only [eqn])⟩

structure Component (s : ℕ) (z : G) where
  f : G →+* ZMod (s^2)
  kill : f z ^ 2 = 0
  other : IsUnit (f (star z))

theorem component {s : ℕ} (hs : s.Prime) (odd : s % 2 = 1) {z : G}
    (hz : normZ z=(s:ℤ)) : Nonempty (Component s z) := by
  have coord := coords hs hz
  have two : ¬(s:ℤ) ∣ 2 := by
    intro h
    have le := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    have := hs.two_le
    omega
  have h2 : IsUnit (2 : ZMod (s^2)) := by simpa using intUnit hs two
  have ha := intUnit hs coord.1
  have hb := intUnit hs coord.2
  let R := ZMod (s^2)
  let A : R := z.re
  let B : R := z.im
  let U := A^2-B^2
  let V := 2*A*B
  have vu : IsUnit V := (h2.mul ha).mul hb
  obtain ⟨v,hv⟩ := vu
  let i : R := -U * ↑v⁻¹
  have iv : i*V= -U := by rw [← hv]; simp [i,mul_assoc]
  have zero : ((s:ℤ):R)^2=0 := by
    rw [Int.cast_natCast]
    rw [←Nat.cast_pow, ZMod.natCast_self]
  have nrm : A^2+B^2=(s:ℤ) := by
    simpa [A,B,normZ] using congrArg (fun x : ℤ => (x:R)) hz
  have uv : U^2+V^2=0 := by
    calc U^2+V^2 = (A^2+B^2)^2 := by dsimp [U,V]; ring
         _ = 0 := by rw [nrm,zero]
  have ii : i*i= -1 := by
    apply (IsUnit.mul_left_inj ((show IsUnit V from ⟨v,hv⟩).pow 2)).mp
    calc i*i*V^2 = (i*V)^2 := by ring
         _ = -1*V^2 := by rw [iv]; linear_combination uv
  let f : G →+* R := Zsqrtd.lift ⟨i,by simpa using ii⟩
  have fz : f z=A+B*i := rfl
  have fb : f (star z)=A-B*i := by
    change _+ ((-z.im:ℤ):R)*i=_
    push_cast; dsimp [A,B]; ring
  have kill : f z ^2=0 := by
    rw [fz]; calc (A+B*i)^2 = U + i*V := by dsimp [U,V]; linear_combination B^2*ii
                  _ = 0 := by rw [iv]; ring
  have unit : IsUnit (f (star z)) := by
    have sum : IsUnit (f z+f (star z)) := by convert h2.mul ha using 1; rw [fz,fb]; ring
    have nilp : IsNilpotent (f z) := ⟨2,kill⟩
    simpa [add_assoc] using nilp.neg.isUnit_add_left_of_commute sum (Commute.all _ _)
  exact ⟨⟨f,kill,unit⟩⟩

#print axioms component
end ThreePrimeResidual
