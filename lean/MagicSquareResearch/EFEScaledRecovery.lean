import MagicSquareResearch.EFEScaledPhase
import MagicSquareResearch.EFEExceptionalFrame

/-! Recover the center roots of the four EFE matrices after separately
scaling the three weight rows. -/
namespace ThreePrimeResidual.EFEScaled
open FullPrime EFEFullPrime EFEExceptional EFEPhaseFibers

def scaledColumn (P : Pattern) (k j l : ℕ) (a b c : G) (i : Fin 4) :=
  factor a ((k:ℤ)*2) ((k:ℤ)*pWeight i) *
  factor b ((j:ℤ)*1) ((j:ℤ)*(if qPositive P i then 1 else -1)) *
  factor c ((l:ℤ)*1) ((l:ℤ)*rWeight P i)

private theorem fits (P : Pattern) (i : Fin 4) :
    0≤2+pWeight i ∧ 0≤2-pWeight i ∧
    0≤1+(if qPositive P i then (1:ℤ) else -1) ∧
    0≤1-(if qPositive P i then (1:ℤ) else -1) ∧
    0≤1+rWeight P i ∧ 0≤1-rWeight P i := by
  cases P <;> fin_cases i <;> decide

theorem scale_factor (a : G) (k : ℕ) (t w : ℤ)
    (plus : 0≤t+w) (minus : 0≤t-w) :
    factor a ((k:ℤ)*t) ((k:ℤ)*w) = factor (a^k) t w := by
  have hk : (0:ℤ)≤k := by positivity
  unfold factor
  rw [show (k:ℤ)*t+(k:ℤ)*w=(k:ℤ)*(t+w) by ring,
      show (k:ℤ)*t-(k:ℤ)*w=(k:ℤ)*(t-w) by ring,
      Int.toNat_mul hk plus,Int.toNat_mul hk minus,Int.toNat_natCast,
      star_pow,pow_mul,pow_mul]

/-- Row rescaling agrees with substituting the three independently
powered Gaussian generators in the original matrix. -/
theorem scaledColumn_eq (P : Pattern) (k j l : ℕ) (a b c : G) :
    scaledColumn P k j l a b c = EFEFullPrime.column P (a^k) (b^j) (c^l) := by
  funext i
  obtain ⟨P₁,P₂,Q₁,Q₂,R₁,R₂⟩ := fits P i
  unfold scaledColumn EFEFullPrime.column
  rw [scale_factor a k 2 _ P₁ P₂,
      scale_factor b j 1 _ Q₁ Q₂,
      scale_factor c l 1 _ R₁ R₂]

private theorem factor_square (a : G) (t w : ℤ) :
    (factor a t w)^2 = (a^2)^(t+w).toNat * (star (a^2))^(t-w).toNat := by
  simp only [factor,mul_pow,star_pow,←pow_mul,Nat.mul_comm]

private theorem factor_square_eq {a b : G} (h : PM (a^2) (b^2))
    {t w : ℤ} (plus : 0≤t+w) (minus : 0≤t-w) : (factor a t w)^2=(factor b t w)^2 := by
  simp only [factor_square]
  rcases h with H|H
  · rw [H]
  · rw [H,star_neg,neg_pow (b^2),neg_pow (star (b^2))]
    let n := (t+w).toNat
    let m := (t-w).toNat
    have N : n+m=2*t.toNat := by dsimp [n,m]; omega
    change ((-1:G)^n*(b^2)^n)*((-1:G)^m*(star (b^2))^m)=(b^2)^n*(star (b^2))^m
    calc
      _ = ((-1:G)^n*(-1:G)^m)*((b^2)^n*(star (b^2))^m) := by ring
      _ = _ := by
        rw [←pow_add,N,pow_mul,neg_sq]
        simp

/-- Changing the sign of either squared generator preserves the stripped
columns, because the two exponents in each factor have even total. -/
theorem stripped_eq_of_directions (P : Pattern) {a a' c c' : G}
    (ha : PM (a^2) (a'^2)) (hc : PM (c^2) (c'^2)) :
    strippedColumn P a c=strippedColumn P a' c' := by
  funext i
  obtain ⟨P₁,P₂,_,_,R₁,R₂⟩ := fits P i
  unfold strippedColumn strip baseColumn
  simp only [mul_pow,factor_square_eq ha P₁ P₂,factor_square_eq hc R₁ R₂]

private theorem factor_odd {z : G} (h : Odd (normZ z)) (t w : ℤ) :
    Odd (normZ (factor z t w)) := by
  rw [factor,normZ_mul,normZ_pow,normZ_pow,normZ_star]
  exact h.pow.mul h.pow

private theorem stripped_odd (P : Pattern) {A C : G}
    (ao : Odd (normZ A)) (co : Odd (normZ C)) (i : Fin 4) :
    Odd (strippedColumn P A C i).re := by
  let f := baseColumn P A C i
  have odd : Odd (normZ f) := by
    unfold f baseColumn
    rw [normZ_mul]
    exact (factor_odd ao _ _).mul (factor_odd co _ _)
  have re : Odd (f^2).re := by
    obtain ⟨n,hn⟩ := odd
    refine ⟨n-f.im^2,?_⟩
    change f.re^2+f.im^2=2*n+1 at hn
    simp only [pow_two,Zsqrtd.re_mul]
    nlinarith only [hn]
  change Odd (strip (qPositive P i) f).re
  cases qPositive P i
  · exact re
  · change Odd (star (f^2)).re
    rwa [Zsqrtd.re_star]

private theorem error_nonzero {z : Fin 4 → G} (h : ∀ i, Odd (z i).re) (s t : Bool) :
    errorPlus z s t ≠ 0 := by
  obtain ⟨x,hx⟩ := h 0
  obtain ⟨y,hy⟩ := h 1
  obtain ⟨v,hv⟩ := h 2
  have odd : Odd (errorPlus z s t).re := by
    cases s <;> cases t <;> simp [errorPlus,signed,hx,hy,hv,Int.odd_iff] <;> omega
  intro hz
  rw [hz] at odd
  obtain ⟨n,hn⟩ := odd
  change (0:ℤ)=2*n+1 at hn
  omega

theorem errorPlus_ne_zero_at_odd (P : Pattern) {a c : G}
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (s t : Bool) :
    errorPlus (strippedColumn P a c) s t≠0 :=
  error_nonzero (stripped_odd P ao co) s t

private theorem odd_power_norm {p : ℕ} (po : p%2=1) {a : G} (na : normZ a=p) (k : ℕ) :
    Odd (normZ (a^k)) := by
  have ao : Odd (normZ a) := by rw [na,Int.odd_iff]; exact_mod_cast po
  rw [normZ_pow]
  exact ao.pow

/-- The full-prime block is q^j, and its fourth power occurs among the
four primitive norms furnished by the same two powered generators. -/
theorem candidate_of_scaled_layout (m : Matrix) {p q r k j l : ℕ} (hq : q.Prime)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1) {a b c : G}
    (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (h : let d := fun i => offset (scaledColumn (fullPattern m) k j l a b c i)
         Layout (d 0) (d 1) (d 2) (d 3)) :
    (q^j)^4 ∈ candidates (fullPattern m) (a^k) (c^l) := by
  dsimp only at h
  simp only [scaledColumn_eq,←full_columns_eq] at h
  rw [columns_eq] at h
  obtain ⟨o,oriented⟩ := signed_layout h
  have proj := (signed_to_projections m o oriented).1
  let z := strippedColumn (fullPattern m) (a^k) (c^l)
  let s := frameSign m 1 o.delta
  let t := frameSign m 2 o.eps
  have odd : ∀ i, Odd (z i).re := stripped_odd _ (odd_power_norm po na k) (odd_power_norm ro nc l)
  have par : FullPrime.proj (b^(4*j)) (errorPlus z s t)=0 := by
    simpa only [←pow_mul,Nat.mul_comm] using proj
  have norm := recover_prime_power hq qo nb (error_nonzero odd s t) par
  apply Finset.mem_image.mpr
  exact ⟨(s,t),Finset.mem_univ _,norm⟩

def depthFiber (x : K) : Set (ℕ × ℕ) :=
  {u | ∃ a : G, u.1.Prime ∧ u.1%2=1 ∧ 0<u.2 ∧ normZ a=(u.1:ℤ) ∧ deepPhase a u.2=x}

theorem depthFiber_subsingleton (x : K) : (depthFiber x).Subsingleton := by
  intro u hu v hv
  obtain ⟨a,hp,po,hk,na,ph⟩ := hu
  obtain ⟨b,hq,qo,hl,nb,qh⟩ := hv
  obtain ⟨H,K⟩ := prime_depth_of_equal_deepPhase hp hq po qo hk hl na nb (ph.trans qh.symm)
  exact Prod.ext H K

theorem finite_depthFiber (x : K) : (depthFiber x).Finite := (depthFiber_subsingleton x).finite

def centers (m : Matrix) (x y : K) : Set ℕ :=
  {e | ∃ (p q r k j l : ℕ) (a b c : G),
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
    p%2=1 ∧ q%2=1 ∧ r%2=1 ∧ 0<k ∧ 0<j ∧ 0<l ∧
    normZ a=p ∧ normZ b=q ∧ normZ c=r ∧ deepPhase a k=x ∧ deepPhase c l=y ∧
    e=p^(2*k)*q^j*r^l ∧
    (let d := fun i => offset (scaledColumn (fullPattern m) k j l a b c i)
     Layout (d 0) (d 1) (d 2) (d 3))}

/-- A single representative of each of the two fixed phases suffices for
the center candidates, even when the middle prime and its depth vary. -/
theorem centers_subset_rootsFor (m : Matrix) {x y : K} {p₀ r₀ k₀ l₀ : ℕ} {a₀ c₀ : G}
    (hp₀ : p₀.Prime) (hr₀ : r₀.Prime) (po₀ : p₀%2=1) (ro₀ : r₀%2=1)
    (hk₀ : 0<k₀) (hl₀ : 0<l₀) (na₀ : normZ a₀=p₀) (nc₀ : normZ c₀=r₀)
    (ax₀ : deepPhase a₀ k₀=x) (cy₀ : deepPhase c₀ l₀=y) :
    centers m x y ⊆ rootsFor (fullPattern m) (a₀^k₀) (c₀^l₀) := by
  rintro e ⟨p,q,r,k,j,l,a,b,c,hp,hq,hr,_,_,_,po,qo,ro,hk,_,hl,na,nb,nc,ax,cy,he,hL⟩
  have AP := ax.trans ax₀.symm
  have CP := cy.trans cy₀.symm
  obtain ⟨ps,ks⟩ := prime_depth_of_equal_deepPhase hp hp₀ po po₀ hk hk₀ na na₀ AP
  obtain ⟨rs,ls⟩ := prime_depth_of_equal_deepPhase hr hr₀ ro ro₀ hl hl₀ nc nc₀ CP
  have ds := stripped_eq_of_directions (fullPattern m)
    (direction_of_equal_deepPhase hp hp₀ po po₀ na na₀ AP)
    (direction_of_equal_deepPhase hr hr₀ ro ro₀ nc nc₀ CP)
  have cand := candidate_of_scaled_layout m hq po qo ro na nb nc hL
  have cands : candidates (fullPattern m) (a^k) (c^l) =
      candidates (fullPattern m) (a₀^k₀) (c₀^l₀) := by unfold candidates; rw [ds]
  rw [cands] at cand
  refine ⟨q^j,cand,?_⟩
  change (normZ (a₀^k₀)).toNat^2*(q^j)*(normZ (c₀^l₀)).toNat=e
  have an : (normZ (a₀^k₀)).toNat=p₀^k₀ := by rw [normZ_pow,na₀,←Int.natCast_pow,Int.toNat_natCast]
  have cn : (normZ (c₀^l₀)).toNat=r₀^l₀ := by rw [normZ_pow,nc₀,←Int.natCast_pow,Int.toNat_natCast]
  rw [an,cn,←pow_mul,Nat.mul_comm k₀ 2,←ps,←ks,←rs,←ls,he]

/-- Every fixed pair of phases has a finite fiber for the independently
rescaled EFE matrix. -/
theorem finite_centers_at_phases (m : Matrix) (x y : K) : (centers m x y).Finite := by
  rcases (centers m x y).eq_empty_or_nonempty with H|⟨e,he⟩
  · rw [H]; exact Set.finite_empty
  obtain ⟨p,q,r,k,j,l,a,b,c,hp,_,hr,_,_,_,po,_,ro,hk,_,hl,na,_,nc,ax,cy,_,_⟩ := he
  exact (finite_rootsFor (fullPattern m) (a^k) (c^l)).subset
    (centers_subset_rootsFor m hp hr po ro hk hl na nc ax cy)

#print axioms scaledColumn_eq
#print axioms stripped_eq_of_directions
#print axioms candidate_of_scaled_layout
#print axioms depthFiber_subsingleton
#print axioms finite_centers_at_phases
end ThreePrimeResidual.EFEScaled

