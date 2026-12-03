import MagicSquareResearch.ThreePrimeBinaryLastAlignment
import MagicSquareResearch.ThreePrimeBinaryLastPhase
import MagicSquareResearch.ThreePrimeBinaryLastHeight
import MagicSquareResearch.ThreePrimeBinaryLastFactors
import MagicSquareResearch.ThreePrimeBinaryLastEndpoint
import MagicSquareResearch.ThreePrimeBinaryCertificate

/-! Physical exclusion of 0000/0101/00*1. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter
namespace Last

private theorem factor_divisor {P Q u : G} (un : u≠0) (prim : EFEComposite.Primitive u)
    (cop : IsCoprime u (star u)) {b : ℤ} (sb : b=1 ∨ b= -1)
    (E : Q*u+(b:G)*star Q*u+(-b:G)*Q*star u=star u*star P) :
    (star u)^2∣P+(b:G)*star Q := by
  have e := congrArg star E
  simp only [star_add,star_mul,star_intCast,star_neg,star_star] at e
  have E' : u*(P+(b:G)*star Q)=(star Q+(b:G)*Q)*star u := by
    push_cast at e ⊢
    linear_combination -e
  have A : u∣star Q+(b:G)*Q := cop.dvd_of_dvd_mul_right (E' ▸ dvd_mul_right ..)
  have D : (normZ u:G)∣star Q+(b:G)*Q := by
    rcases sb with rfl|rfl
    · have h : star Q+((1:ℤ):G)*Q=((2*Q.re:ℤ):G) := by
        ext <;> simp [Zsqrtd.re_add,Zsqrtd.im_add] <;> ring
      rw [h] at A ⊢
      exact map_dvd (Int.castRingHom G) (primitive_norm_dvd_integer prim A)
    · let I : G := ⟨0,1⟩
      have h : star Q+((-1:ℤ):G)*Q=(-I)*((2*Q.im:ℤ):G) := by
        ext <;> simp [I,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
      have hh : (star Q+((-1:ℤ):G)*Q)*I=((2*Q.im:ℤ):G) := by
        rw [h]
        ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
      have A' : u∣((2*Q.im:ℤ):G) := hh ▸ dvd_mul_of_dvd_left A I
      have D' := map_dvd (Int.castRingHom G) (primitive_norm_dvd_integer prim A')
      rw [h]
      exact dvd_mul_of_dvd_right D' _
  obtain ⟨w,W⟩ := D
  refine ⟨w,mul_left_cancel₀ un ?_⟩
  rw [E',W,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  ring

private theorem normalized {A : Fin 3 → G} (B : Blocks A) {p n : ℕ} (hp : p.Prime)
    (N : normZ (A 2)=(p:ℤ)^n) {b c d μ h : ℤ}
    (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1) (bound : |μ*h|<6)
    (E : let P := (A 0)^4; let Q := (A 1)^4; let u := (A 2)^2
         Q*u+(b:G)*star Q*u+(c:G)*Q*star u=(μ:G)*star u*star P)
    (F : let P := (A 0)^4; let Q := (A 1)^4; let u := (A 2)^2
         2*P*u+(c:G)*P*star u+(d:G)*star P*u=(2*h:G)*star u*star Q) : False := by
  let z := A 2
  let u := z^2
  let P := (A 0)^4
  let Q := (A 1)^4
  have q0 := EFEComposite.nonzero_of_norm_gt (B.big 1)
  have z0 := EFEComposite.nonzero_of_norm_gt (B.big 2)
  have un : u≠0 := pow_ne_zero 2 z0
  have prim := EFEComposite.primitive_pow (B.primitive 2) (B.odd 2) 2
  have Qp := EFEComposite.primitive_pow (B.primitive 1) (B.odd 1) 4
  have ax := EFEComposite.pow_off_axes (B.primitive 2) (B.odd 2) (B.big 2) (show 0<2 by decide)
  have uo : Odd (normZ u) := by rw [normZ_pow]; exact (B.odd 2).pow
  have co := cop_conj prim uo
  have big : 12<normZ u := by
    have no : normZ z≠3 := by
      intro N
      have H := congrArg (fun x : ℤ => (x:ZMod 4)) N
      have table : ∀ s t : ZMod 4, s^2+t^2≠3 := by decide
      exact table _ _ (by simpa [normZ] using H)
    have gt := B.big 2
    obtain ⟨v,V⟩ := B.odd 2
    have lb : 4≤normZ z := by change 1<normZ z at gt; change normZ z=2*v+1 at V; omega
    rw [normZ_pow]
    nlinarith [mul_nonneg (show 0≤normZ z-4 by omega) (show 0≤normZ z+4 by omega)]
  have p8 := (fourth_eight (A 0) (B.odd 0)).1
  have q8 := (fourth_eight (A 1) (B.odd 1)).1
  have u8 : AtEight (u^2) 1 := by rw [show u^2=z^4 by dsimp [u]; ring]; exact (fourth_eight z (B.odd 2)).1
  have s8 : AtEight (u*star u) 1 := by
    rw [←Zsqrtd.norm_eq_mul_conj,←normZ_eq,normZ_pow,Int.cast_pow]
    exact (fourth_eight z (B.odd 2)).2
  obtain ⟨m1,h1,db,cb⟩ := phase_cases un co prim big (pow_ne_zero 4 q0) p8 q8 u8 s8 sb sc sd bound E F
  subst μ; subst h; subst d; subst c
  dsimp only at E F
  simp only [Int.cast_one,one_mul,mul_one] at E F
  have e : Q*u+(b:G)*star Q*u+(-b:G)*Q*star u=star u*star P := E
  have f : 2*P*u+(-b:G)*P*star u+(b:G)*star P*u=2*star u*star Q := F
  obtain ⟨k,_,ph,qh,key⟩ := height Qp ax.1 ax.2 sb e f
  have div : (star z)^4∣P+(b:G)*star Q := by
    simpa only [u,star_pow,←pow_mul,Nat.reduceMul] using factor_divisor un prim co sb e
  have neq : normZ (A 0)≠normZ (A 1) := by
    intro eq
    have C := B.cop 0 1 (by decide)
    rw [eq,Nat.coprime_self] at C
    have g := B.big 1
    have S := Int.natCast_natAbs (normZ (A 1))
    rw [abs_of_nonneg (show 0≤normZ (A 1) by omega)] at S
    omega
  have place := placement (B.primitive 2) (B.odd 2) (B.big 2) hp N (B.cop 2 0 (by decide)) neq sb div
  let L := normZ (A 0)
  let R := normZ (A 1)
  let s := normZ z
  let M := max L R
  have lp : 0<L := by have H := B.big 0; omega
  have rp : 0<R := by have H := B.big 1; omega
  have sp : 0<s := by have H := B.big 2; change 1<s at H; omega
  change normZ ((A 0)^4)<25*normZ (z^2)^3 at ph
  change normZ ((A 1)^4)<25*normZ (z^2)^3 at qh
  rw [normZ_pow,normZ_pow] at ph qh
  have boundM : M^4<25*s^6 := by
    dsimp only [M]
    rcases le_total L R with h|h
    · rw [max_eq_right h]; nlinarith only [qh]
    · rw [max_eq_left h]; nlinarith only [ph]
  have mp : 0<M := lt_of_lt_of_le lp (le_max_left ..)
  have boundM' : M^2<5*s^3 := by
    apply (sq_lt_sq₀ (sq_nonneg M) (mul_nonneg (by decide) (pow_nonneg sp.le _))).mp
    nlinarith only [boundM]
  have sum : (L+R)^2≤(2*M)^2 := by
    have a : L≤M := le_max_left .. 
    have b : R≤M := le_max_right ..
    exact (sq_le_sq₀ (add_nonneg lp.le rp.le) (mul_nonneg (by decide) mp.le)).mpr (by linarith)
  have small : s<20 := by
    have H : s*s^3<20*s^3 := by
      change s^4≤(L+R)^2 at place
      nlinarith only [sum,place,boundM']
    exact lt_of_mul_lt_mul_right H (pow_nonneg sp.le _)
  exact endpoint (B.odd 2) small ax.2 b k key

/-- Class 17 has no physical fit when the third block has prime-power norm.
No size order or primality hypothesis is imposed on either full block. -/
theorem excluded {A : Fin 3 → G} (B : Blocks A) {p n : ℕ} (hp : p.Prime)
    (N : normZ (A 2)=(p:ℤ)^n) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord 17 A) x y) : False := by
  obtain ⟨x',y',μ,h,U,V,_,_,_,_,bound⟩ := two_quotients (n:=17) (by decide) (by decide) B distinct fit
  obtain ⟨a,b,c,d,sa,sb,sc,sd,E,F⟩ := alignment B U V (MagicNumbers.magnitudes_of_fits distinct fit).1
  rcases sa with rfl|rfl
  · apply normalized B hp N sb sc sd (μ:=μ) (h:=h) (by simpa using bound)
    · push_cast at E ⊢; linear_combination E
    · push_cast at F ⊢; linear_combination F
  · apply normalized B hp N (b:= -b) (c:= -c) (d:= -d) (μ:= -μ) (h:= -h)
      (by omega) (by omega) (by omega) (by simpa using bound)
    · push_cast at E ⊢; linear_combination -E
    · push_cast at F ⊢; linear_combination -F

end Last

/-- The physical certificate supplies the needed support for every
permutation of the three norms. -/
theorem last_excluded {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {m x y : ℤ} (distinct : (grid m x y).Injective2) : ¬RealizesClass 17 p q r x y := by
  rintro ⟨A,i,B,H,fit⟩
  have N := H 2
  generalize eq : inverseRow i 2 = j at N
  clear eq
  fin_cases j
  · exact Last.excluded B hp (n:=2) (by simpa using N) distinct fit
  · exact Last.excluded B hq (n:=1) (by simpa using N) distinct fit
  · exact Last.excluded B hr (n:=1) (by simpa using N) distinct fit

#print axioms Last.excluded
#print axioms last_excluded
end ThreePrimeResidual.Physical.Binary

