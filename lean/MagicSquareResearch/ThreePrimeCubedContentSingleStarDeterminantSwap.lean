import MagicSquareResearch.ThreePrimeCubedContentSingleStarDeterminant

/-! The second opposite phase pattern reduces to the same determinant
after exchanging the two axial directions. The coordinate product
in the pure projected comparison gives the sharper quadratic height. -/
namespace ThreePrimeResidual.CubedContent.SingleStar
open MagicSquareCenter StageTwo Physical FullPrime
open Physical.Binary.ThreeBlock

private theorem unit_four {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬(p:ℤ) ∣ a) :
    IsUnit (a : ZMod ((p^2)^2)) := by
  have hn : ¬p ∣ a.natAbs := fun h => ha (Int.natCast_dvd.mpr h)
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d:=4) (by decide) (a:=a.natAbs)).2 hn
  rw [←pow_mul,show (2*2:ℕ)=4 by decide]
  cases a with
  | ofNat a => simpa using hu
  | negSucc a => simpa [add_comm] using hu.neg

private theorem cancel_four {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬(p:ℤ) ∣ a)
    (h : (↑((p^2)^2):ℤ) ∣ a*b) : (↑((p^2)^2):ℤ) ∣ b := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  rw [Int.cast_mul] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((unit_four hp ha).mul_right_inj.mp (by simpa using e))

private theorem two_free {p : ℕ} (hp : p.Prime) (po : p % 2 = 1) : ¬(p:ℤ)∣2 := by
  intro h
  have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
  have := hp.two_le
  omega

private theorem fourth_height {p : ℕ} (hp : p.Prime) (po : p % 2=1) {w : G}
    (free : ¬(p:ℤ)∣normZ w) (axes : (w^2).re≠0 ∧ (w^2).im≠0)
    (div : (↑((p^2)^2):ℤ) ∣ (w^2).re ∨ (↑((p^2)^2):ℤ) ∣ (w^2).im) :
    (p:ℤ)^8 < 2*normZ w := by
  let a := w.re
  let b := w.im
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have two := two_free hp po
  have ab : ¬((p:ℤ)∣a ∧ (p:ℤ)∣b) := by
    rintro ⟨d,e⟩
    exact free (dvd_add (d.trans (dvd_pow_self _ (by decide : 2≠0)))
      (e.trans (dvd_pow_self _ (by decide : 2≠0))))
  have pm : ¬((p:ℤ)∣a-b ∧ (p:ℤ)∣a+b) := by
    rintro ⟨d,e⟩
    have da : (p:ℤ)∣2*a := by rw [show 2*a=(a+b)+(a-b) by ring]; exact dvd_add e d
    have db : (p:ℤ)∣2*b := by rw [show 2*b=(a+b)-(a-b) by ring]; exact dvd_sub e d
    exact ab ⟨(pr.dvd_mul.mp da).resolve_left two,(pr.dvd_mul.mp db).resolve_left two⟩
  have split {x y : ℤ} (h : ¬((p:ℤ)∣x ∧ (p:ℤ)∣y))
      (dv : (↑((p^2)^2):ℤ)∣x*y) : (↑((p^2)^2):ℤ)∣x ∨ (↑((p^2)^2):ℤ)∣y := by
    by_cases hx : (p:ℤ)∣x
    · exact Or.inl (cancel_four hp (fun hy => h ⟨hx,hy⟩) (mul_comm x y ▸ dv))
    · exact Or.inr (cancel_four hp hx dv)
  have limit {u : ℤ} (h : (↑((p^2)^2):ℤ)∣u) (ne : u≠0) : (p:ℤ)^8≤u^2 := by
    have d := Int.le_of_dvd (abs_pos.mpr ne) (show (↑((p^2)^2):ℤ) ∣ |u| by rwa [dvd_abs])
    simp only [Nat.cast_pow,←pow_mul] at d
    nlinarith only [pow_le_pow_left₀ (show (0:ℤ)≤(p:ℤ)^4 by positivity) d 2,sq_abs u]
  have E : (w^2).re=(a-b)*(a+b) := by simp [pow_two,Zsqrtd.re_mul,a,b]; ring
  have F : (w^2).im=2*(a*b) := by simp [pow_two,Zsqrtd.im_mul,a,b]; ring
  have bound : (p:ℤ)^8 ≤ 2*(a^2+b^2) := by
    rcases div with h|h
    · rw [E] at h
      have n : (a-b)*(a+b) ≠ 0 := E ▸ axes.1
      rcases split pm h with hm|hp
      · nlinarith only [limit hm (left_ne_zero_of_mul n),sq_nonneg (a+b)]
      · nlinarith only [limit hp (right_ne_zero_of_mul n),sq_nonneg (a-b)]
    · rw [F] at h
      have n : a*b≠0 := by intro hh; exact axes.2 (by rw [F,hh,mul_zero])
      rcases split ab (cancel_four hp two h) with ha|hb
      · nlinarith only [limit ha (left_ne_zero_of_mul n),sq_nonneg a,sq_nonneg b]
      · nlinarith only [limit hb (right_ne_zero_of_mul n),sq_nonneg a,sq_nonneg b]
  obtain ⟨i,hi⟩ := (odd_prime po).pow (n:=8)
  change (p:ℤ)^8 < 2*(a^2+b^2)
  omega


def swappedCode : ProfileCode := (2000,12,202)

private def permuted (D : PrimeWords) : Fin 4 → G :=
  ![words D swappedCode.indices 0,words D swappedCode.indices 1,
    words D swappedCode.indices 3,words D swappedCode.indices 2]

private def stripped (D : PrimeWords) : Fin 4 → G :=
  ![D.a^8*(star D.a)^4*D.b^4,(star D.a)^12*(star D.b)^4,
    (star D.a)^12*D.b^4,D.a^12*(D.q:G)^2]

private theorem align (D : PrimeWords) (j : Fin 4) :
    |(D.c^4*stripped D j).im|=|offset (permuted D j)| := by
  have q : (D.q:G)=D.b*star D.b := by
    rw [←Int.cast_natCast,←D.nb,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have E : D.c^4*stripped D j =
      (if j.val=0 ∨ j.val=3 then star ((permuted D j)^2) else (permuted D j)^2) := by
    fin_cases j <;> norm_num [stripped,permuted,swappedCode,ProfileCode.indices,words,profile,
      fullWord,generators,exponents,block,star_pow,star_mul,mul_pow,star_star,q,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] <;> ring
  rw [E]
  split
  · rw [Zsqrtd.im_star,abs_neg] <;> rfl
  · rfl

private theorem edge_swap (D : PrimeWords) (L : HasLayout D swappedCode.indices) :
    Layout (offset (permuted D 0)) (offset (permuted D 1))
      (offset (permuted D 2)) (offset (permuted D 3)) := by
  obtain ⟨x,y,h₀,h₁,h₂,h₃⟩ := L
  refine ⟨x,-y,h₀,?_,?_,?_⟩
  · rcases h₁ with e|e
    · exact Or.inr (congrArg Neg.neg e)
    · exact Or.inl (by rw [e,neg_neg] <;> rfl)
  · have eq : permuted D 2 = words D swappedCode.indices 3 := rfl
    simpa only [eq,sub_eq_add_neg] using h₃
  · have eq : permuted D 3 = words D swappedCode.indices 2 := rfl
    simpa only [eq,sub_neg_eq_add] using h₂

/-- 2000/0012/0202 leaves a pure p⁴ projection of the two opposite
fourth powers of the starred generator. Factoring its coordinates
gives p⁸ < 2q², incompatible with the q² skew projection. -/
theorem excluded_swapped (D : PrimeWords) (L : HasLayout D swappedCode.indices) : False := by
  have nz : D.c^4≠0 := by
    apply pow_ne_zero
    apply EFEComposite.nonzero_of_norm_gt
    rw [D.nc]
    exact_mod_cast D.hr.one_lt
  obtain ⟨σ,C⟩ := signed_cross nz (edge_swap D L) (align D)
  obtain ⟨ρ,B⟩ := Coupled.signed_layout L
  have aP := primitive_gaussian_power D.hp D.po D.na 2
  have aN : normZ (D.a^2)=(D.p:ℤ)^2 := by rw [normZ_pow,D.na]
  have aO : Odd (normZ (D.a^2)) := by rw [aN]; exact (odd_prime D.po).pow
  obtain ⟨P⟩ := EFERunge.component_at_divisor aP aO (s:=D.p^2)
    (by simpa only [aN,Nat.cast_pow] using (dvd_refl ((D.p:ℤ)^2)))
  let f := P.f
  let V := stripped D
  have kill : f D.a^4=0 := by simpa only [f,map_pow,←pow_mul] using P.kill
  have unit : IsUnit (f (star D.a)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (f (star D.a)*f (star D.a)) by
      simpa only [f,star_pow,star_mul,map_pow,map_mul,pow_two] using P.other)
  have ka (n : ℕ) (h : 4≤n) : f D.a^n=0 := by
    rw [show n=4+(n-4) by omega,pow_add,kill,zero_mul]
  have bUnit : IsUnit (f D.b) ∧ IsUnit (f (star D.b)) :=
    EFERunge.units_at_coprime_norm f (s:=D.p^2) (by
      rw [D.nb,Int.natAbs_natCast]
      exact ((Nat.coprime_primes D.hp D.hq).mpr D.pq).pow_left 2)
  have bN : (D.q:G)=D.b*star D.b := by
    rw [←Int.cast_natCast,←D.nb,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have bq : IsUnit (f (D.q:G)) := by rw [bN,map_mul]; exact bUnit.1.mul bUnit.2
  have v0 : f (V 0)=0 := by simp [V,stripped,ka 8 (by decide)]
  have w0 : f (star (V 0))=0 := by simp [V,stripped,star_mul,star_pow,kill]
  have w1 : f (star (V 1))=0 := by simp [V,stripped,star_mul,star_pow,ka 12 (by decide)]
  have w2 : f (star (V 2))=0 := by simp [V,stripped,star_mul,star_pow,ka 12 (by decide)]
  have w3 : IsUnit (f (star (V 3))) := by
    simpa [V,stripped,star_mul,star_pow,star_natCast] using (bq.pow 2).mul (unit.pow 12)
  have E := corner_face f σ C v0 w0 w1 w2 w3
  have E' : PM (f ((D.b^2)^2)) (f (star ((D.b^2)^2))) := by
    apply pm_cancel (unit.pow 12)
    simpa [V,stripped,star_pow,map_pow,←pow_mul,mul_comm] using pm_symm E
  have bp : EFEComposite.Primitive D.b := by
    simpa using primitive_gaussian_power D.hq D.qo D.nb 1
  have bo : Odd (normZ D.b) := by rw [D.nb]; exact odd_prime D.qo
  have bg : 1<normZ D.b := by rw [D.nb]; exact_mod_cast D.hq.one_lt
  have axes : ((D.b^2)^2).re≠0 ∧ ((D.b^2)^2).im≠0 := by
    simpa only [←pow_mul] using EFEComposite.pow_off_axes bp bo bg (by decide : (0:ℕ)<4)
  have free : ¬(D.p:ℤ)∣normZ (D.b^2) := by
    rw [normZ_pow,D.nb]
    intro h
    have d : D.p∣D.q^2 := by exact_mod_cast h
    exact D.pq ((Nat.prime_dvd_prime_iff_eq D.hp D.hq).mp (D.hp.dvd_of_dvd_pow d))
  have height := fourth_height D.hp D.po free axes (coordinates_four D.hp D.po f E')
  rw [normZ_pow,D.nb] at height
  have Q := (show Coupled.PairSpec from ⟨false,2,0,3,4,0⟩).height D
    (I:=swappedCode.indices) (by decide) B (by decide)
  change 6*(D.q:ℤ)^2 < ((D.p:ℤ)^4*(D.r:ℤ)^0)^2 at Q
  nlinarith only [height,Q,sq_nonneg (D.q:ℤ)]

theorem square_excluded_swapped (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D swappedCode.indices) (g 0 0-g 1 1) (g 0 2-g 1 1)) : False :=
  excluded_of_lines (fun L _ => excluded_swapped D L) lines distinct fit

#print axioms square_excluded_swapped
end ThreePrimeResidual.CubedContent.SingleStar
