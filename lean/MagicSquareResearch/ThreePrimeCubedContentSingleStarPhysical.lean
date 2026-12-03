import MagicSquareResearch.ThreePrimeCubedContentSingleStarNormalize

/-! Divisibility of the four physical displacements is independent of the
choice of Gaussian generators or of a canonical signature. -/
namespace ThreePrimeResidual.CubedContent.SingleStar
open StageTwo Physical MagicSquareCenter
open Physical.Binary.ThreeBlock

private theorem extreme_unit {s : ℕ} (hs : s.Prime) {z t : G} (P : Component s z)
    (u : IsUnit (P.f t)) :
    ¬(s:ℤ)∣offset ((star z)^2*t) := by
  let w := (star z)^2*t
  have U : IsUnit (P.f w) := by simpa [w] using (P.other.pow 2).mul u
  have Z : P.f (star w)=0 := by simp [w,star_mul,star_pow,P.kill]
  have E : IsUnit (diff P.f w) := by simpa [diff,Z] using U.pow 2
  rw [diff_eq] at E
  have V := isUnit_of_mul_isUnit_right E
  rintro ⟨k,h⟩
  change offset w=(s:ℤ)*k at h
  rw [h,Int.cast_mul,Int.cast_natCast] at V
  have S : IsUnit (s:ZMod (s^2)) := isUnit_of_mul_isUnit_left V
  exact ((ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (by decide) (a:=s)).mp S) (dvd_refl _)

private theorem local_extreme {s a b : ℕ} (hs : s.Prime) (ha : a.Prime) (hb : b.Prime)
    (sa : s≠a) (sb : s≠b) (odd : s % 2=1)
    {z u v : G} (N : normZ z=s) (A : normZ u=a) (B : normZ v=b)
    (n i j k : ℕ) (extreme : i=0 ∨ i=2) :
    ¬(s:ℤ) ∣ offset (block z 2 i*(block u n j*block v 2 k)) := by
  let t := block u n j*block v 2 k
  have units (f : G →+* ZMod (s^2)) : IsUnit (f t) := by
    obtain ⟨U,U'⟩ := norm_units hs ha sa A f
    obtain ⟨V,V'⟩ := norm_units hs hb sb B f
    simp only [t,block,map_mul,map_pow]
    exact ((U.pow _).mul (U'.pow _)).mul ((V.pow _).mul (V'.pow _))
  change ¬(s:ℤ) ∣ offset (block z 2 i*t)
  rcases extreme with rfl|rfl
  · obtain ⟨P⟩ := component hs odd N
    simpa [block] using extreme_unit hs P (units P.f)
  · obtain ⟨P⟩ := component hs odd ((normZ_star _).trans N)
    simpa [block,star_star] using extreme_unit hs P (units P.f)

/-- At a simple prime, divisibility of a represented offset is equivalent
to the balanced entry in its row. -/
theorem simple_divides_iff (D : PrimeWords) {I : Indices} (range : InRange I)
    (b : Bool) (j : Fin 4) :
    ((Coupled.activePrime D b:ℤ)∣offset (words D I j)) ↔ I j (Coupled.activeRow b)=1 := by
  refine ⟨?_,fun h => (dvd_pow_self _ (by decide : 2≠0)).trans (Coupled.simple_star_dvd D b h)⟩
  intro dv
  by_contra N
  cases b
  · have H : I j 1 ≤ 2 := range j 1
    have X : I j 1=0 ∨ I j 1=2 := by change I j 1≠1 at N; omega
    have W : words D I j = block D.b 2 (I j 1)*(block D.a 6 (I j 0)*block D.c 2 (I j 2)) := by
      change block D.a 6 (I j 0)*block D.b 2 (I j 1)*block D.c 2 (I j 2)=_
      ac_rfl
    rw [W] at dv
    exact local_extreme D.hq D.hp D.hr D.pq.symm D.qr D.qo D.nb D.na D.nc 6 _ _ _ X dv
  · have H : I j 2 ≤ 2 := range j 2
    have X : I j 2=0 ∨ I j 2=2 := by change I j 2≠1 at N; omega
    have W : words D I j = block D.c 2 (I j 2)*(block D.a 6 (I j 0)*block D.b 2 (I j 1)) := by
      change block D.a 6 (I j 0)*block D.b 2 (I j 1)*block D.c 2 (I j 2)=_
      ac_rfl
    rw [W] at dv
    exact local_extreme D.hr D.hp D.hq D.pr.symm D.qr.symm D.ro D.nc D.na D.nb 6 _ _ _ X dv

def HasDivisor (s : ℕ) (x y : ℤ) : Prop :=
  ∃ j : Fin 4, (s:ℤ) ∣ directions x y j

instance (s : ℕ) (x y : ℤ) : Decidable (HasDivisor s x y) := by
  unfold HasDivisor
  infer_instance

private theorem exists_four (p : Fin 4 → Prop) :
    (∃ j, p j) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 := by
  constructor
  · rintro ⟨j,h⟩
    fin_cases j
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩

private theorem fit_divisors {W : Fin 4 → G} {x y : ℤ} (fit : Fits W x y) (s : ℕ) :
    (∃ j, (s:ℤ)∣offset (W j)) ↔ HasDivisor s x y := by
  have transfer {a b : ℤ} (h : |a|=|b|) : ((s:ℤ)∣a) ↔ (s:ℤ)∣b := by
    rcases abs_eq_abs.mp h with h|h <;> simp [h]
  unfold HasDivisor
  rw [exists_four,exists_four]
  change ((s:ℤ)∣offset (W 0)) ∨ ((s:ℤ)∣offset (W 1)) ∨
    ((s:ℤ)∣offset (W 2)) ∨ ((s:ℤ)∣offset (W 3)) ↔
    ((s:ℤ)∣x) ∨ ((s:ℤ)∣y) ∨ ((s:ℤ)∣x+y) ∨ ((s:ℤ)∣x-y)
  rcases fit.1 with P|P <;> rcases fit.2 with Q|Q <;>
    rw [transfer P.1,transfer P.2,transfer Q.1,transfer Q.2] <;> tauto

theorem rowStar_iff_divisor (D : PrimeWords) {I : Indices} (range : InRange I)
    {x y : ℤ} (fit : Fits (words D I) x y) (b : Bool) :
    rowStar I (Coupled.activeRow b)=true ↔ HasDivisor (Coupled.activePrime D b) x y := by
  unfold rowStar
  rw [decide_eq_true_eq,←fit_divisors fit]
  exact ⟨fun ⟨j,h⟩ => ⟨j,(simple_divides_iff D range b j).mpr h⟩,
    fun ⟨j,h⟩ => ⟨j,(simple_divides_iff D range b j).mp h⟩⟩

private theorem star_matches (code : ProfileCode) (i : Fin 3) :
    Coupled.hasStar code i = rowStar code.indices i := by
  apply Bool.eq_iff_iff.mpr
  unfold Coupled.hasStar
  rw [List.contains_iff_mem, List.mem_ofFn]
  simp [rowStar,eq_comm]

/-- Every actual p³qr board having any simple-prime divisor of a direction
has a representative in the kernel catalogue, with the original primes. -/
theorem square_remaining_with_primes {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (root : e=p^3*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (someDivisor : HasDivisor q (g 0 0-g 1 1) (g 0 2-g 1 1) ∨
      HasDivisor r (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    ∃ (code : ProfileCode) (D : PrimeWords), code ∈ Coupled.remaining ∧
      D.p=p ∧ ((D.q=q ∧ D.r=r) ∨ (D.q=r ∧ D.r=q)) ∧
      Fits (words D code.indices) (g 0 0-g 1 1) (g 0 2-g 1 1) ∧
      starCount code.indices =
        (if HasDivisor q (g 0 0-g 1 1) (g 0 2-g 1 1) then 1 else 0) +
        (if HasDivisor r (g 0 0-g 1 1) (g 0 2-g 1 1) then 1 else 0) := by
  obtain ⟨D,I,ep,eq,er,ran,F,unique,mid⟩ := recover_square lines distinct sq center root hp hq hr pq pr qr
  have Q := rowStar_iff_divisor D ran F false
  have R := rowStar_iff_divisor D ran F true
  change rowStar I 1=true ↔ HasDivisor D.q _ _ at Q
  change rowStar I 2=true ↔ HasDivisor D.r _ _ at R
  rw [eq] at Q
  rw [er] at R
  have star : ∃ j : Fin 4, I j 1=1 ∨ I j 2=1 := by
    rcases someDivisor with h|h
    · obtain ⟨j,E⟩ := of_decide_eq_true (Q.mpr h)
      exact ⟨j,Or.inl E⟩
    · obtain ⟨j,E⟩ := of_decide_eq_true (R.mpr h)
      exact ⟨j,Or.inr E⟩
  have board := ((lines_iff g s).mp lines).2
  obtain ⟨code,D',mem,F',same,count⟩ :=
    geometric_of_fit_preserving ran (board ▸ distinct) F unique mid star
  have old := remaining_of_census (geometric_catalogue_mem mem) D' lines distinct F'
  have final := Coupled.remaining_of_fit old D' lines distinct F'
  obtain ⟨p',lower⟩ := same
  have norm : D'.p=p ∧ ((D'.q=q ∧ D'.r=r) ∨ (D'.q=r ∧ D'.r=q)) := by
    refine ⟨p'.symm.trans ep,?_⟩
    rcases lower with ⟨q',r'⟩|⟨q',r'⟩
    · exact Or.inl ⟨q'.symm.trans eq,r'.symm.trans er⟩
    · exact Or.inr ⟨r'.symm.trans er,q'.symm.trans eq⟩
  refine ⟨code,D',final,norm.1,norm.2,F',?_⟩
  change starCount code.indices = _
  rw [count]
  unfold starCount
  have indicator (b : Bool) (P : Prop) [Decidable P] (e : b=true ↔ P) :
      b.toNat = if P then 1 else 0 := by
    cases b
    · have hp : ¬P := fun h => Bool.false_ne_true (e.mpr h)
      exact (if_neg hp).symm
    · have hp : P := e.mp rfl
      exact (if_pos hp).symm
  exact congrArg₂ (·+·) (indicator _ _ Q) (indicator _ _ R)

/-- At least one simple prime of the center root divides none of the four
offsets. This statement takes only the original board and its prime data. -/
theorem square_free_simple_prime {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (root : e=p^3*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    let d := directions (g 0 0-g 1 1) (g 0 2-g 1 1)
    (∀ j, ¬(q:ℤ)∣d j) ∨ (∀ j, ¬(r:ℤ)∣d j) := by
  by_cases Q : HasDivisor q (g 0 0-g 1 1) (g 0 2-g 1 1)
  case neg => exact Or.inl (fun j h => Q ⟨j,h⟩)
  by_cases R : HasDivisor r (g 0 0-g 1 1) (g 0 2-g 1 1)
  case neg => exact Or.inr (fun j h => R ⟨j,h⟩)
  exfalso
  obtain ⟨code,D,mem,_,_,_,count⟩ := square_remaining_with_primes lines distinct sq center root
    hp hq hr pq pr qr (Or.inl Q)
  have H := List.all_eq_true.mp Coupled.remaining_one_star code mem
  rw [star_matches,star_matches] at H
  simp only [Q,R,if_true] at count
  unfold starCount at count
  cases a : rowStar code.indices 1 <;> cases b : rowStar code.indices 2 <;> simp_all

#print axioms simple_divides_iff
#print axioms square_remaining_with_primes
#print axioms square_free_simple_prime
end ThreePrimeResidual.CubedContent.SingleStar
