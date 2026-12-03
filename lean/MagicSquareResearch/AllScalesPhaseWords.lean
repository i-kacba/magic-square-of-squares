import MagicSquareResearch.GlobalQuartetFactors
import MagicSquareResearch.ThreePrimeResidualLayout

/-! Division of every matching Gaussian word by a rational prime of the grid scale. -/
namespace AllScalesPhase

open ThreePrimeResidual GlobalQuartet

private theorem offset_coords (w : G) : offset w = 2*w.re*w.im := by
  rw [offset,pow_two,Zsqrtd.im_mul]
  ring

private theorem dyadic_coords {x y : ℤ} (h : (4:ℤ) ∣ x^2+y^2) :
    (2:ℤ) ∣ x ∧ (2:ℤ) ∣ y := by
  have H := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2+y^2) 4).mpr h
  push_cast at H
  have table : ∀ x y : ZMod 4, x^2+y^2=0 → x^2=0 ∧ y^2=0 := by decide
  obtain ⟨X,Y⟩ := table _ _ H
  have p : Prime (2:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have D (u : ℤ) (U : (u:ZMod 4)^2=0) : (2:ℤ) ∣ u :=
    p.dvd_of_dvd_pow ((by decide : (2:ℤ) ∣ 4).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (u^2) 4).mp (by simpa only [Int.cast_pow] using U)))
  exact ⟨D x X,D y Y⟩

/-- A rational prime divides both Gaussian coordinates when its square
divides the norm and squared-word offset. -/
theorem word_dvd_of_prime_square {p : ℕ} (hp : p.Prime) {w : G}
    (N : (p:ℤ)^2 ∣ normZ w) (O : (p:ℤ)^2 ∣ offset w) : (p:G) ∣ w := by
  have coords : (p:ℤ) ∣ w.re ∧ (p:ℤ) ∣ w.im := by
    by_cases two : p=2
    · subst p
      exact dyadic_coords (by simpa [normZ] using N)
    · have hP : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
      have notTwo : ¬ (p:ℤ) ∣ 2 := by
        intro h
        have D : p ∣ 2 := by exact_mod_cast h
        exact two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp D)
      have root : (p:ℤ) ∣ (p:ℤ)^2 := dvd_pow_self _ (by decide)
      have plus : (p:ℤ) ∣ w.re+w.im := by
        apply hP.dvd_of_dvd_pow (n:=2)
        rw [show (w.re+w.im)^2=normZ w+offset w by rw [normZ,offset_coords]; ring]
        exact dvd_add (root.trans N) (root.trans O)
      have minus : (p:ℤ) ∣ w.re-w.im := by
        apply hP.dvd_of_dvd_pow (n:=2)
        rw [show (w.re-w.im)^2=normZ w-offset w by rw [normZ,offset_coords]; ring]
        exact dvd_sub (root.trans N) (root.trans O)
      constructor
      · apply (hP.dvd_mul.mp (show (p:ℤ) ∣ 2*w.re by
          rw [show 2*w.re=(w.re+w.im)+(w.re-w.im) by ring]
          exact dvd_add plus minus)).resolve_left notTwo
      · apply (hP.dvd_mul.mp (show (p:ℤ) ∣ 2*w.im by
          rw [show 2*w.im=(w.re+w.im)-(w.re-w.im) by ring]
          exact dvd_sub plus minus)).resolve_left notTwo
  obtain ⟨x,hx⟩ := coords.1
  obtain ⟨y,hy⟩ := coords.2
  refine ⟨(⟨x,y⟩ : G), ?_⟩
  ext <;> simp [hx,hy]

private theorem norm_scale (p : ℕ) (v : G) :
    normZ ((p:G)*v) = (p:ℤ)^2*normZ v := by
  rw [normZ_mul]
  simp [normZ]

private theorem offset_scale (p : ℕ) (v : G) :
    offset ((p:G)*v) = (p:ℤ)^2*offset v := by
  rw [offset,mul_pow,←Nat.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_natCast,
    Zsqrtd.im_natCast,zero_mul,add_zero,Nat.cast_pow]
  rfl

private theorem phase_scale {p : ℕ} (hp : p≠0) (v : G) :
    gaussPhase ((p:G)*v) = gaussPhase v := by
  have cast : ((p:G):ℂ) = (p:ℂ) := map_natCast GaussianInt.toComplex p
  have scalar : gaussPhase (p:G) = 1 := by
    rw [gaussPhase,star_natCast,cast,div_self (by exact_mod_cast hp)]
  rw [gaussPhase_mul,scalar,one_mul]

/-- Divide any compatible Gaussian word and preserve its phase exactly. -/
theorem divide_word {p e e' : ℕ} (hp : p.Prime) (root : e=p*e') {w : G} {d d' : ℤ}
    (N : w.norm.natAbs=e^2) (F : |offset w|=|d|) (scale : d=(p:ℤ)^2*d') :
    ∃ v : G, w=(p:G)*v ∧ v.norm.natAbs=e'^2 ∧ |offset v|=|d'| ∧ gaussPhase w=gaussPhase v := by
  have rootSq : (e:ℤ)^2=(p:ℤ)^2*(e':ℤ)^2 := by rw [root,Nat.cast_mul,mul_pow]
  have norm : normZ w=(e:ℤ)^2 := by
    have H := congrArg (fun n : ℕ => (n:ℤ)) N
    rwa [GaussianInt.abs_natCast_norm,←normZ_eq,Nat.cast_pow] at H
  have normD : (p:ℤ)^2 ∣ normZ w := ⟨(e':ℤ)^2,norm.trans rootSq⟩
  have offD : (p:ℤ)^2 ∣ offset w := by
    have D : (p:ℤ)^2 ∣ d := ⟨d',scale⟩
    rcases abs_eq_abs.mp F with H|H
    · rw [H]
      exact D
    · rw [H]
      exact dvd_neg.mpr D
  obtain ⟨v,W⟩ := word_dvd_of_prime_square hp normD offD
  have p2 : (p:ℤ)^2≠0 := by
    have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
    positivity
  have norm' : normZ v=(e':ℤ)^2 := by
    rw [W,norm_scale,rootSq] at norm
    exact mul_left_cancel₀ p2 norm
  refine ⟨v,W,?_,?_,?_⟩
  · rw [←normZ_eq,norm',←Nat.cast_pow,Int.natAbs_natCast]
  · have H : (p:ℤ)^2*|offset v|=(p:ℤ)^2*|d'| := by
      simpa only [W,offset_scale,scale,abs_mul,abs_of_nonneg (sq_nonneg (p:ℤ))] using F
    exact mul_left_cancel₀ p2 H
  · rw [W,phase_scale hp.ne_zero]

#print axioms word_dvd_of_prime_square
#print axioms divide_word

end AllScalesPhase
