import MagicSquareResearch.EFEPhaseFibers
import MagicSquareResearch.WitnessPrimePowerRecovery
import MagicSquareResearch.EFEExceptionalSmallQuotient

/-! Primitive phase directions at arbitrary positive row depth. -/
namespace ThreePrimeResidual.EFEScaled
open FullPrime EFEPhaseFibers

noncomputable def deepPhase (a : G) (k : ℕ) : K := phase (a^k)

theorem deepPhase_eq (a : G) (k : ℕ) :
    deepPhase a k = (emb a / emb (star a))^(2*k) := by
  simp only [deepPhase,phase,star_pow,map_pow,div_pow,←pow_mul,Nat.mul_comm]

private theorem parallel_of_phase_eq {a b : G} (ha : a≠0) (hb : b≠0)
    (eq : phase a=phase b) : proj (a^2) (b^2)=0 := by
  have n (w : G) (hw : w≠0) : emb ((star w)^2)≠0 :=
    emb_ne (pow_ne_zero _ (by simpa using hw))
  have cross := (div_eq_div_iff (n a ha) (n b hb)).mp eq
  rw [←map_mul,←map_mul] at cross
  have H := (IsFractionRing.injective G K) cross
  have S : star (a^2)*b^2 = star (star (a^2)*b^2) := by
    rw [star_mul,star_star,star_pow,star_pow]
    simpa only [mul_comm] using H.symm
  have I := congrArg (fun z : G => z.im) S
  change (star (a^2)*b^2).im = -(star (a^2)*b^2).im at I
  unfold proj
  omega

private theorem norm_zero {a : G} (h : normZ a=0) : a=0 := by
  change a.re^2+a.im^2=0 at h
  have re : a.re^2=0 := le_antisymm (by nlinarith only [h,sq_nonneg a.im]) (sq_nonneg _)
  have im : a.im^2=0 := le_antisymm (by nlinarith only [h,sq_nonneg a.re]) (sq_nonneg _)
  ext
  · change a.re=0
    by_contra hn
    exact pow_ne_zero 2 hn re
  · change a.im=0
    by_contra hn
    exact pow_ne_zero 2 hn im

private theorem collinear_of_same_norm {a b : G} (hn : normZ a=normZ b) (h : proj a b=0) :
    PM a b := by
  let d := a.re*b.re+a.im*b.im
  have E : a.re*b.im-a.im*b.re=0 := by
    simpa [proj,Zsqrtd.im_mul,sub_eq_add_neg] using h
  have sq : d^2=(normZ a)^2 := by
    calc
      d^2 = d^2+(a.re*b.im-a.im*b.re)^2 := by rw [E]; simp
      _ = normZ a * normZ b := by dsimp [d,normZ]; ring
      _ = (normZ a)^2 := by rw [←hn,pow_two]
  have F : (d-normZ a)*(d+normZ a)=0 := by linear_combination sq
  rcases mul_eq_zero.mp F with H|H
  · left
    apply sub_eq_zero.mp
    apply norm_zero
    change (a.re-b.re)^2+(a.im-b.im)^2=0
    dsimp [d,normZ] at hn H
    linear_combination -2*H-hn
  · right
    apply eq_neg_of_add_eq_zero_left
    apply norm_zero
    change (a.re+b.re)^2+(a.im+b.im)^2=0
    dsimp [d,normZ] at hn H
    linear_combination 2*H-hn

theorem primitive_direction_of_equal_phase {a b : G} (ha : a≠0) (hb : b≠0)
    (pa : (a^2).re.natAbs.Coprime (a^2).im.natAbs)
    (pb : (b^2).re.natAbs.Coprime (b^2).im.natAbs) (eq : phase a=phase b) :
    PM (a^2) (b^2) := by
  have par := parallel_of_phase_eq ha hb eq
  have H := primitive_norm_of_parallel pa (pow_ne_zero _ hb) par
  have gcd : Int.gcd (b^2).re (b^2).im=1 := pb
  simp only [primitiveNorm,gcd,one_pow,Nat.div_one] at H
  have nonneg (w : G) : 0≤normZ w := by unfold normZ; positivity
  have N : normZ (a^2)=normZ (b^2) := by
    have I := congrArg (fun n : ℕ => (n:ℤ)) H.symm
    simpa only [Int.natCast_natAbs,abs_of_nonneg (nonneg _)] using I
  exact collinear_of_same_norm N par

theorem direction_of_equal_deepPhase {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : p%2=1) (qo : q%2=1) {a b : G} (na : normZ a=p) (nb : normZ b=q)
    (eq : deepPhase a k=deepPhase b l) : PM ((a^k)^2) ((b^l)^2) :=
  primitive_direction_of_equal_phase
    (pow_ne_zero _ (generator_ne hp na)) (pow_ne_zero _ (generator_ne hq nb))
    (by simpa only [pow_mul] using primitive_gaussian_power hp po na (k*2))
    (by simpa only [pow_mul] using primitive_gaussian_power hq qo nb (l*2)) eq

/-- A fixed powered phase determines both the rational prime and the positive depth. -/
theorem prime_depth_of_equal_deepPhase {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : p%2=1) (qo : q%2=1) (hk : 0<k) (hl : 0<l)
    {a b : G} (na : normZ a=p) (nb : normZ b=q)
    (eq : deepPhase a k=deepPhase b l) : p=q ∧ k=l := by
  have nr : normZ ((a^k)^2)=normZ ((b^l)^2) := by
    rcases direction_of_equal_deepPhase hp hq po qo na nb eq with H|H
    · rw [H]
    · rw [H]
      change (-(b^l)^2 : G).re^2 + (-(b^l)^2 : G).im^2 =
        ((b^l)^2).re^2 + ((b^l)^2).im^2
      simp
  simp only [normZ_pow,na,nb,←pow_mul] at nr
  have N : p^(k*2)=q^(l*2) := by exact_mod_cast nr
  obtain ⟨P,K⟩ := hp.pow_inj' hq (by omega : k*2≠0) (by omega : l*2≠0) N
  exact ⟨P,by omega⟩

private theorem phase_of_pm_sq {a b : G} (h : PM (a^2) (b^2)) : phase a=phase b := by
  unfold phase
  simp only [←star_pow]
  rcases h with H|H
  · rw [H]
  · rw [H,star_neg,map_neg,map_neg]
    by_cases hz : emb (star (b^2))=0
    · simp only [hz,neg_zero,div_zero]
    · apply (div_eq_div_iff (neg_ne_zero.mpr hz) hz).2
      ring

private theorem unit_sq {u : G} (hu : IsUnit u) : u^2=1 ∨ u^2= -1 := by
  have hn : normZ u=1 := normZ_eq u ▸ (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) u).2 hu
  have H : u.re^2+u.im^2=1 := hn
  rcases EFEExceptional.small_norm_axis (Or.inl H) with R|I
  · right
    ext <;> simp [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,R]
    nlinarith only [H,R]
  · left
    ext <;> simp [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,I]
    nlinarith only [H,I]

/-- Gaussian unit rotations can change the sign of the recovered primitive
direction, and both signs give exactly the same powered phase. -/
theorem deepPhase_unit (a : G) (k : ℕ) {u : G} (hu : IsUnit u) :
    deepPhase (u*a) k = deepPhase a k := by
  apply phase_of_pm_sq
  have E : ((u*a)^k)^2=(u^2)^k*((a^k)^2) := by
    rw [←pow_mul,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 2 k]
  rcases unit_sq hu with H|H
  · left
    rw [E,H,one_pow,one_mul]
  · rw [E,H]
    rcases Nat.even_or_odd k with even|odd
    · left
      rw [even.neg_one_pow,one_mul]
    · right
      rw [odd.neg_one_pow,neg_one_mul]

#print axioms deepPhase_eq
#print axioms direction_of_equal_deepPhase
#print axioms prime_depth_of_equal_deepPhase
#print axioms deepPhase_unit
end ThreePrimeResidual.EFEScaled

