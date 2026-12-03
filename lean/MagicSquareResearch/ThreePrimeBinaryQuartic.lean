import MagicSquareResearch.CollisionCurve

/-! The auxiliary quartic of Schwarz, two-block-exponent-one §6.
Translation by 7 gives the model x(x-7)(x-8). -/
namespace ThreePrimeResidual.Physical.Binary.Quartic
open MagicSquareDescent195

set_option maxHeartbeats 2400000

private abbrev e : ℚ := 7
private abbrev f : ℚ := 8
private abbrev a' : ℤ := 30
private abbrev b' : ℤ := 1
def OnCurve (x y : ℚ) := y^2=x*(x-e)*(x-f)
def Split (x : ℚ) := f<x ∧ IsSquare x ∧ IsSquare (x-e) ∧ IsSquare (x-f)
def dup (x : ℚ) := (x^2-e*f)^2/(4*x*(x-e)*(x-f))

/-- The dual quartic sieve upgrades one square to three. -/
theorem split_of_square {x y : ℚ} (h : OnCurve x y) (hy : y ≠ 0)
    (hs : IsSquare x) : Split x := by
  obtain ⟨s, hs⟩ := hs.exists_sq
  have hn : x * (x-e) * (x-f) ≠ 0 := h ▸ pow_ne_zero _ hy
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  have hf := (mul_ne_zero_iff.mp hn).2
  have hs0 : s ≠ 0 := fun eq => hx (by simp [hs, eq])
  let z := 2*x-e-f+2*y/s
  have disc : (y/s)^2 = (x-e)*(x-f) := by
    rw [div_pow, ← hs]
    exact (div_eq_iff hx).mpr (by unfold OnCurve at h; linear_combination h)
  have quad : z^2 -(4*x-2*e-2*f)*z+(f-e)^2 = 0 := by
    dsimp [z]
    rw [show 2*y/s = 2*(y/s) by ring]
    linear_combination 4*disc
  have hz : z ≠ 0 := by intro eq; norm_num [eq, e, f] at quad
  have dual : (2*s*z)^2 = z^3 + (a' : ℚ)*z^2 + (b' : ℚ)*z := by
    rw [mul_pow, mul_pow, ← hs]
    norm_num [a', b', e, f] at quad ⊢
    linear_combination -z*quad
  obtain ⟨d,hd,dvd,hq,t,ht⟩ := quartic_of_point hz dual
  have units : d=1 ∨ d= -1 := by
    have bound := Nat.le_of_dvd (by decide : 0<(1:ℤ).natAbs) (Int.natAbs_dvd_natAbs.mpr dvd)
    have nz : d≠0 := by rintro rfl; norm_num at dvd
    change d.natAbs≤1 at bound; omega
  have h1 := units.resolve_right (fun nd => by
    subst d
    obtain ⟨r,s,n,C,H⟩ := hq
    norm_num [a',b'] at H
    have H' := congrArg (fun z : ℤ => (z:ZMod 16)) H
    push_cast at H'
    have check : ∀ r s n : ZMod 16, n^2= -r^4+30*r^2*s^2-s^4 → r.val%2=0 ∧ s.val%2=0 := by decide +kernel
    obtain ⟨er,es⟩ := check r s n (by convert H' using 1 <;> ring)
    have dvd2 (v : ℤ) (ev : (v:ZMod 16).val%2=0) : (2:ℤ)∣v := by
      have := ZMod.val_intCast (n:=16) v; omega
    have bad := C.isRelPrime (dvd2 r er) (dvd2 s es)
    have impossible : (2:ℤ) ∣ 1 := bad.dvd
    norm_num at impossible)
  have zsq : z = t^2 := by simpa [h1] using ht
  have ht0 : t ≠ 0 := fun eq => hz (by simp [zsq, eq])
  have sqe : x-e = ((z+(f-e))/(2*t))^2 := by
    rw [div_pow, mul_pow, ← zsq]
    field_simp
    linear_combination -quad
  have sqf : x-f = ((z-(f-e))/(2*t))^2 := by
    rw [div_pow, mul_pow, ← zsq]
    field_simp
    linear_combination -quad
  have xf : f < x := by
    have := sq_nonneg ((z-(f-e))/(2*t))
    linarith [lt_of_le_of_ne (by linarith : 0 ≤ x-f) (Ne.symm hf)]
  exact ⟨xf, (isSquare_iff_exists_sq _).mpr ⟨s, hs⟩,
    (isSquare_iff_exists_sq _).mpr ⟨_,sqe⟩, (isSquare_iff_exists_sq _).mpr ⟨_,sqf⟩⟩

/-- The four sign choices in the classical square-root formula yield halves.
One choice suffices for descent. -/
theorem half_of_split {x : ℚ} (h : Split x) :
    ∃ u v : ℚ, OnCurve u v ∧ v ≠ 0 ∧ dup u = x := by
  obtain ⟨_,h0,h1,h2⟩ := h
  obtain ⟨s,hs⟩ := h0.exists_sq
  obtain ⟨r,hr⟩ := h1.exists_sq
  obtain ⟨t,ht⟩ := h2.exists_sq
  have he : e = s^2-r^2 := by linarith
  have hf : f = s^2-t^2 := by linarith
  have sr : s+r ≠ 0 := by intro eq; have z := mul_eq_zero_of_left eq (s-r); nlinarith only [z,he,show (0:ℚ)<e by norm_num [e]]
  have st : s+t ≠ 0 := by intro eq; have z := mul_eq_zero_of_left eq (s-t); nlinarith only [z,hf,show (0:ℚ)<f by norm_num [f]]
  have rt : r+t ≠ 0 := by intro eq; have z := mul_eq_zero_of_left eq (r-t); nlinarith only [z,he,hf, show e<f by norm_num [e,f]]
  let u := (s+r)*(s+t)
  let v := u*(r+t)
  have v0 : v ≠ 0 := mul_ne_zero (mul_ne_zero sr st) rt
  have ue : u-e = (s+r)*(r+t) := by dsimp [u]; rw [he]; ring
  have uf : u-f = (s+t)*(r+t) := by dsimp [u]; rw [hf]; ring
  have oncurve : OnCurve u v := by unfold OnCurve; rw [ue,uf]; dsimp [v,u]; ring
  refine ⟨u,v,oncurve,v0,?_⟩
  have nu : u^2-e*f = 2*s*v := by dsimp [v,u]; rw [he,hf]; ring
  rw [dup,nu,show 4*u*(u-e)*(u-f) = 4*v^2 by unfold OnCurve at oncurve; linear_combination -4*oncurve, hs]
  field_simp
  ring

private def movedX (x : ℚ) : Fin 4 → ℚ :=
  ![x,e*f/x,e*(x-f)/(x-e),f*(x-e)/(x-f)]
private def movedY (x y : ℚ) : Fin 4 → ℚ :=
  ![y,e*f*y/x^2,e*(e-f)*y/(x-e)^2,f*(f-e)*y/(x-f)^2]
private def coefficient : Fin 4 → ℕ :=
  ![1,7*8,7,8]
private def multiplier (x y : ℚ) : Fin 4 → ℚ :=
  ![1,1/x,(x-f)/y,(x-e)/y]

private theorem translations {x y : ℚ} (h : OnCurve x y) (hy : y ≠ 0) (i : Fin 4) :
    OnCurve (movedX x i) (movedY x y i) ∧ movedY x y i ≠ 0 ∧ dup (movedX x i) = dup x ∧
    movedX x i = (coefficient i:ℚ)*x*(multiplier x y i)^2 := by
  have hn : x*(x-e)*(x-f) ≠ 0 := h ▸ pow_ne_zero _ hy
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  have he := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have hf := (mul_ne_zero_iff.mp hn).2
  have en : e ≠ 0 := by norm_num [e]
  have fnn : f ≠ 0 := by norm_num [f]
  have ef : e-f ≠ 0 := by norm_num [e,f]
  have fe : f-e ≠ 0 := by norm_num [e,f]
  have hh : y^2 = x*(x-e)*(x-f) := h
  have ym : movedY x y i ≠ 0 := by
    fin_cases i <;> simp [movedY, hy,hx,he,hf,en,fnn,ef,fe]
  have hm : OnCurve (movedX x i) (movedY x y i) := by
    fin_cases i <;> simp [OnCurve,movedX,movedY,div_pow,mul_pow,hh] <;> field_simp <;> ring
  refine ⟨hm,ym,?_,?_⟩
  · have mn : movedX x i * (movedX x i-e) * (movedX x i-f) ≠ 0 := hm ▸ pow_ne_zero _ ym
    unfold dup
    apply (div_eq_div_iff (by rw [show 4*movedX x i*(movedX x i-e)*(movedX x i-f) =
        4*(movedX x i*(movedX x i-e)*(movedX x i-f)) by ring]; exact mul_ne_zero (by norm_num) mn)
      (by rw [show 4*x*(x-e)*(x-f) = 4*(x*(x-e)*(x-f)) by ring]; exact mul_ne_zero (by norm_num) hn)).mpr
    fin_cases i <;> simp [movedX] <;> field_simp <;> ring
  · fin_cases i <;> simp [movedX,multiplier,coefficient,div_pow,hh,e,f] <;>
      (field_simp [e,f]; try ring)

private theorem representative {x y : ℚ} (h : OnCurve x y) (hy : y≠0) :
    ∃ z, Split z ∧ dup z=dup x := by
  have hn : x*(x-e)*(x-f)≠0 := h ▸ pow_ne_zero _ hy
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  obtain ⟨d,D,dvd,_,t,H⟩ := quartic_of_point (a:= -15) (b:=56) hx (y:=y) (by
    unfold OnCurve at h; norm_num [e,f] at h ⊢; linear_combination h)
  have xp : 0<x := by
    by_contra! neg
    have xn := lt_of_le_of_ne neg hx
    have K := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg xn (by dsimp [e]; linarith : x-e<0))
      (by dsimp [f]; linarith : x-f<0)
    exact (not_lt_of_ge (h ▸ sq_nonneg y)) K
  have dp : 0<d := by
    by_contra! N
    exact (not_lt_of_ge (H ▸ mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast N) (sq_nonneg t))) xp
  have upper := Int.le_of_dvd (by decide : (0:ℤ)<56) dvd
  have nod : ¬ (4:ℤ)∣d := fun d4 => by
    have absurd := D (2:ℤ) (by simpa using d4 : (2:ℤ)*2∣d)
    have impossible : (2:ℤ) ∣ 1 := absurd.dvd
    norm_num at impossible
  have cases' : d=1 ∨ d=2 ∨ d=7 ∨ d=14 := by
    have H1 : 56%d=0 := Int.emod_eq_zero_of_dvd dvd
    have H2 : d%4≠0 := fun h => nod (Int.dvd_of_emod_eq_zero h)
    interval_cases d <;> norm_num at *
  have moved : ∃ i : Fin 4, ∃ k : ℤ, ↑(coefficient i)*d=k^2 := by
    rcases cases' with rfl|rfl|rfl|rfl
    · exact ⟨0,1,by decide⟩
    · exact ⟨3,4,by decide⟩
    · exact ⟨2,7,by decide⟩
    · exact ⟨1,28,by decide⟩
  obtain ⟨i,k,K⟩ := moved
  obtain ⟨hm,ym,du,eq⟩ := translations h hy i
  have Q : ((coefficient i:ℕ):ℚ)*(d:ℚ)=(k:ℚ)^2 := by exact_mod_cast K
  refine ⟨_,split_of_square hm ym ((isSquare_iff_exists_sq _).mpr ⟨(k:ℚ)*t*multiplier x y i,?_⟩),du⟩
  rw [eq,H, mul_pow,mul_pow,←Q]; ring

private theorem squares_num {x s t : ℚ} (a : ℕ) (S : x=s^2) (T : x-a=t^2) :
    s.num^2-t.num^2=(a:ℤ)*(s.den:ℤ)^2 := by
  have denSq := Rat.sub_natCast_den x a
  change (x-a).den=x.den at denSq
  rw [T,S,Rat.den_pow,Rat.den_pow] at denSq
  have denEq : t.den=s.den := (Nat.pow_left_inj (by decide : 2≠0)).mp denSq
  have ds : (s.den:ℚ)≠0 := by exact_mod_cast s.den_ne_zero
  have sq : s^2-t^2=a := by linarith
  rw [←s.num_div_den,←t.num_div_den,denEq] at sq
  field_simp [ds] at sq
  rw [mul_comm]; exact_mod_cast sq

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

private theorem split_negative {x : ℚ} (H : Split x) : v₂ x<0 := by
  obtain ⟨_,hs,hr,ht⟩ := H
  obtain ⟨s,S⟩ := hs.exists_sq
  obtain ⟨r,R⟩ := hr.exists_sq
  obtain ⟨t,T⟩ := ht.exists_sq
  have A := squares_num 7 S R
  have B := squares_num 8 S T
  have a := congrArg (fun n : ℤ => (n:ZMod 16)) A
  have b := congrArg (fun n : ℤ => (n:ZMod 16)) B
  push_cast at a b
  have check : ∀ s r t d : ZMod 16, s^2-r^2=7*d^2 → s^2-t^2=8*d^2 → d.val%2=0 := by decide +kernel
  have even := check s.num r.num t.num s.den (by simpa using a) (by simpa using b)
  rw [ZMod.val_natCast] at even
  have dv : 2∣s.den := by omega
  have nd : ¬2∣s.num.natAbs := fun hn => Nat.prime_two.not_dvd_one (s.reduced.gcd_eq_one ▸ Nat.dvd_gcd hn dv)
  have vp := one_le_padicValNat_of_dvd s.den_ne_zero dv
  have vs : v₂ s<0 := by
    change (padicValNat 2 s.num.natAbs:ℤ)-(padicValNat 2 s.den:ℤ)<0
    rw [padicValNat.eq_zero_of_not_dvd nd]; omega
  rw [S,padicValRat.pow]; norm_num; omega

private theorem grows {x : ℚ} (H : Split x) : (-v₂ x).toNat < (-v₂ (dup x)).toNat := by
  have hv := split_negative H
  have xp := H.1
  have hx : 0<x := lt_trans (by decide : 0<f) xp
  have he : x-e≠0 := by dsimp [e,f] at *; linarith
  have hf : x-f≠0 := by linarith
  have hn : x^2-e*f≠0 := by dsimp [e,f] at *; nlinarith only [xp,sq_nonneg (x-8)]
  have en : e≠0 := by decide
  have fnn : f≠0 := by decide
  have vE : v₂ e=0 := by decide +kernel
  have vF : v₂ f=3 := by decide +kernel
  have vEF : v₂ (e*f)=3 := by decide +kernel
  have r := MagicSquareSecant35.v_sub_lt he hx.ne' en (by omega)
  have t := MagicSquareSecant35.v_sub_lt hf hx.ne' fnn (by omega)
  have n := MagicSquareSecant35.v_sub_lt hn (pow_ne_zero 2 hx.ne') (mul_ne_zero en fnn)
    (by rw [padicValRat.pow,vEF]; norm_num; omega)
  rw [dup,padicValRat.div (pow_ne_zero _ hn) (by positivity : 4*x*(x-e)*(x-f)≠0),
    padicValRat.pow,padicValRat.mul (by positivity) hf,padicValRat.mul (by positivity) he,
    padicValRat.mul (by norm_num) hx.ne',n,r,t,padicValRat.pow, show v₂ 4=2 by decide +kernel]
  norm_num; omega

theorem zero_ordinate {x y : ℚ} (h : OnCurve x y) : y=0 := by
  by_contra hy
  obtain ⟨x₀,h₀,_⟩ := representative h hy
  let P (n : ℕ) := ∃ x : ℚ, Split x ∧ (-v₂ x).toNat=n
  have E : ∃ n, P n := ⟨_,x₀,h₀,rfl⟩
  classical
  obtain ⟨z,hz,ez⟩ := Nat.find_spec E
  obtain ⟨u,v,hu,hv,ed⟩ := half_of_split hz
  obtain ⟨w,hw,ew⟩ := representative hu hv
  have lt := grows hw
  rw [ew,ed,ez] at lt
  exact (Nat.not_lt_of_ge (Nat.find_min' E ⟨w,hw,rfl⟩)) lt

theorem quartic_zero {t w : ℚ} (H : w^2=4*t^4-3*t^2+1) : t=0 := by
  by_contra ht
  let X := 2*(1-w)/t^2
  have E : t^2*(X^2-16)=4*(X-3) := by
    dsimp [X]; field_simp; linear_combination 4*H
  have Y := zero_ordinate (x:=X+4) (y:=t*(X^2-16)/2) (by
    unfold OnCurve; dsimp only [e,f]; linear_combination (X^2-16)*E/4)
  have F : X^2-16=0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp Y).resolve_right (by norm_num))).resolve_left ht
  rw [F] at E
  nlinarith

#print axioms quartic_zero
end ThreePrimeResidual.Physical.Binary.Quartic
