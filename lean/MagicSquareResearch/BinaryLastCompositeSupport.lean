import MagicSquareResearch.BinaryLastComposite
import MagicSquareResearch.EFERungeCompositeComponent

/-! Local restrictions on the rational prime support of a class 17 fit. -/
namespace ThreePrimeResidual.Physical.Binary.Last.Composite

/-- Two has a fourth root modulo the square of the entire third norm. -/
theorem fourth_root {A : Fin 3 → G} (B : Blocks A) (H : Obstruction A) :
    ∃ r : ZMod ((normZ (A 2)).natAbs^2), r^4=2 := by
  let n := (normZ (A 2)).natAbs
  let R := ZMod (n^2)
  have hn : (n:ℤ)=normZ (A 2) := by
    rw [Int.natCast_natAbs,abs_of_nonneg]
    unfold normZ
    positivity
  have C := (Int.isCoprime_iff_nat_coprime.mpr (B.cop 2 1 (by decide))).pow_left (m:=2)
  obtain ⟨u,v,bez⟩ := C
  have b := congrArg (Int.castRingHom R) bez
  have D : ((n^2:ℕ):ℤ) ∣ (normZ (A 0))^4-2*(normZ (A 1))^4 := by
    simpa [hn] using H.norm_difference
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (n^2)).mpr D
  have n0 : (n^2:R)=0 := by
    rw [←Nat.cast_pow]
    exact ZMod.natCast_self (n^2)
  have b' : (v:R)*(normZ (A 1):R)=1 := by
    simpa [R,←hn,Int.cast_add,Int.cast_mul,Int.cast_pow,n0] using b
  have d' : (normZ (A 0):R)^4=2*(normZ (A 1):R)^4 := by
    apply sub_eq_zero.mp
    simpa [R] using d
  refine ⟨(normZ (A 0):R)*(v:R),?_⟩
  change ((normZ (A 0):R)*(v:R))^4=2
  rw [mul_pow,d',mul_assoc,←mul_pow,mul_comm (normZ (A 1):R),b',one_pow,mul_one]

/-- Every prime divisor of the third norm inherits the fourth-root constraint. -/
theorem fourth_root_at_prime {A : Fin 3 → G} (B : Blocks A) (H : Obstruction A)
    {p : ℕ} (dv : p ∣ (normZ (A 2)).natAbs) : ∃ r : ZMod p, r^4=2 := by
  obtain ⟨r,h⟩ := fourth_root B H
  let f := ZMod.castHom (dv.trans (dvd_pow_self _ (by decide : 2≠0))) (ZMod p)
  exact ⟨f r,by simpa only [map_pow,map_ofNat] using congrArg f h⟩

/-- Primitivity and odd norm provide a square root of −1 at each prime in the
third block. -/
theorem prime_split {A : Fin 3 → G} (B : Blocks A) {p : ℕ} (hp : p.Prime)
    (dv : p ∣ (normZ (A 2)).natAbs) : p%4=1 := by
  have hn : ((normZ (A 2)).natAbs:ℤ)=normZ (A 2) := by
    rw [Int.natCast_natAbs,abs_of_nonneg]
    unfold normZ
    positivity
  have di : (p:ℤ) ∣ normZ (A 2) := by rw [←hn]; exact_mod_cast dv
  obtain ⟨P⟩ := EFERunge.component_at_divisor (B.primitive 2) (B.odd 2) di
  have po : p%2=1 := by
    by_contra no
    have eq := hp.eq_two_or_odd.resolve_right (by simpa [Nat.odd_iff] using no)
    subst p
    obtain ⟨x,h⟩ := B.odd 2
    obtain ⟨y,k⟩ := di
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  let f : G →+* ZMod p := (ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p)).comp P.f
  let J : G := ⟨0,1⟩
  have e : f J ^ 2 = -1 := by rw [←map_pow,show J^2= -1 by decide,map_neg,map_one]
  have sq : IsSquare (-1:ZMod p) := ⟨f J,by simpa [pow_two] using e.symm⟩
  have := ZMod.exists_sq_eq_neg_one_iff.mp sq
  omega

private theorem no_fourth_17 : ∀ z : ZMod 17, z^4≠2 := by decide +kernel
private theorem no_fourth_41 : ∀ z : ZMod 41, z^4≠2 := by decide +kernel

/-- Each rational prime of a class 17 third norm is 1 modulo 8, and
its size is at least 73. The only possible prime below 89 is 73. -/
theorem prime_restrictions {A : Fin 3 → G} (B : Blocks A) (H : Obstruction A)
    {p : ℕ} (hp : p.Prime) (dv : p ∣ (normZ (A 2)).natAbs) :
    p%8=1 ∧ (p=73 ∨ 89≤p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have split := prime_split B hp dv
  have ne : p≠2 := by omega
  obtain ⟨r,R⟩ := fourth_root_at_prime B H dv
  have two : IsSquare (2:ZMod p) := ⟨r^2,by rw [←pow_two,←pow_mul]; exact R.symm⟩
  have residue := (ZMod.exists_sq_eq_two_iff ne).mp two
  have eight : p%8=1 := by omega
  refine ⟨eight,?_⟩
  by_contra! h
  have small : p=1 ∨ p=9 ∨ p=17 ∨ p=25 ∨ p=33 ∨ p=41 ∨ p=49 ∨
      p=57 ∨ p=65 ∨ p=81 := by omega
  rcases small with hp'|hp'|hp'|hp'|hp'|hp'|hp'|hp'|hp'|hp' <;> subst p
  · exact (by decide : ¬Nat.Prime 1) hp
  · exact (by decide : ¬Nat.Prime 9) hp
  · exact no_fourth_17 r R
  · exact (by decide : ¬Nat.Prime 25) hp
  · exact (by decide : ¬Nat.Prime 33) hp
  · exact no_fourth_41 r R
  · exact (by decide : ¬Nat.Prime 49) hp
  · exact (by decide : ¬Nat.Prime 57) hp
  · exact (by decide : ¬Nat.Prime 65) hp
  · exact (by decide : ¬Nat.Prime 81) hp

/-- Both sides of the split have a rational prime. Distinctness and
the local restriction give the lower bound 73·89 for the third norm. -/
theorem third_norm_lower_bound {A : Fin 3 → G} (B : Blocks A) (H : Obstruction A) :
    6497 ≤ normZ (A 2) := by
  let s := (normZ (A 2)).natAbs
  let v := (normZ H.plus).natAbs
  let w := (normZ H.minus).natAbs
  have C : v.Coprime w := Int.isCoprime_iff_nat_coprime.mp H.coprime
  have eq : s=v*w := by
    have e := congrArg (fun z => (normZ z).natAbs) H.factorization
    simpa [s,v,w,normZ_star,normZ_mul,Int.natAbs_mul] using e
  have V := H.plus_nontrivial
  have W := H.minus_nontrivial
  have ev : (v:ℤ)=normZ H.plus := Int.natAbs_of_nonneg (by omega)
  have ew : (w:ℤ)=normZ H.minus := Int.natAbs_of_nonneg (by omega)
  have v0 : 0<v := by omega
  have w0 : 0<w := by omega
  have vn : v≠1 := by omega
  have wn : w≠1 := by omega
  obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd vn
  obtain ⟨q,hq,qw⟩ := Nat.exists_prime_and_dvd wn
  have ne : p≠q := by
    intro e
    subst q
    exact hp.ne_one (Nat.dvd_one.mp (C.gcd_eq_one ▸ Nat.dvd_gcd pv qw))
  have pd : p∣s := by rw [eq]; exact pv.trans (dvd_mul_right ..)
  have qd : q∣s := by rw [eq]; exact qw.trans (dvd_mul_left ..)
  have p' := (prime_restrictions B H hp pd).2
  have q' := (prime_restrictions B H hq qd).2
  have lower : 6497 ≤ p*q := by
    rcases p' with rfl|p' <;> rcases q' with rfl|q'
    · exact (ne rfl).elim
    · exact Nat.mul_le_mul_left 73 q'
    · exact Nat.mul_le_mul_right 73 p'
    · exact (show 6497≤89*89 by decide).trans (Nat.mul_le_mul p' q')
  have s0 : 0<normZ (A 2) := by have := B.big 2; omega
  have bound : (6497:ℕ) ≤ s := by
    rw [eq]
    exact lower.trans (Nat.mul_le_mul (Nat.le_of_dvd v0 pv) (Nat.le_of_dvd w0 qw))
  have cast : (s:ℤ)=normZ (A 2) := Int.natAbs_of_nonneg s0.le
  rw [←cast]
  exact_mod_cast bound

#print axioms prime_restrictions
#print axioms third_norm_lower_bound

#print axioms fourth_root
#print axioms fourth_root_at_prime
#print axioms prime_split
end ThreePrimeResidual.Physical.Binary.Last.Composite
