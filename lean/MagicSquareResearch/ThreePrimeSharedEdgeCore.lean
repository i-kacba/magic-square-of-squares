import MagicSquareResearch.ThreePrimeDoubleInteriorCore
import MagicSquareResearch.ThreePrimeStageSevenArithmetic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Arithmetic of the one-to-one and one-to-two comparisons at a shared edge. -/
namespace ThreePrimeResidual.SharedEdge
open EFEExceptional

/-- Either orientation of the one-to-two comparison. -/
def Skew {A : Type*} [CommRing A] (f : G →+* A) (Q : G) : Prop :=
  PM (f (Q^8)) (2*f (star (Q^8))) ∨ PM (f (star (Q^8))) (2*f (Q^8))

def Compare {A : Type*} [CommRing A] (f : G →+* A) (Q : G) (doubled : Bool) : Prop :=
  if doubled then Skew f Q else PM (f (Q^8)) (f (star (Q^8)))

/-- The extra residue conditions on a modulus of a one-to-two comparison. -/
def SkewPrime (p : ℕ) : Prop :=
  p%8=1 ∧ (2:ZMod p)^((p-1)/4)=1 ∧ (p%16=1 → (2:ZMod p)^((p-1)/8)=1)

private def reduction (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p)

private theorem unit_of_red {p : ℕ} (hp : p.Prime) {z : ZMod (p^2)}
    (h : reduction p z≠0) : IsUnit z := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have H : (z.val : ZMod p)≠0 := by
    simpa only [reduction,ZMod.natCast_val,ZMod.castHom_apply] using h
  simpa [ZMod.cast_id] using
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d:=2) (by decide) (a:=z.val)).2
      (fun d => H ((ZMod.natCast_eq_zero_iff ..).2 d))

private theorem square_pm_one {p : ℕ} (hp : p.Prime) (po : p%2=1)
    {z : ZMod (p^2)} (sq : z^2=1) : PM z 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let f := reduction p
  have H : (z-1)*(z+1)=0 := by linear_combination sq
  by_cases h : f (z-1)=0
  · have u : IsUnit (z+1) := by
      apply unit_of_red hp
      change f (z+1)≠0
      intro hz
      have E : f (z+1)-f (z-1)=f 2 := by rw [←map_sub]; congr 1; ring
      rw [hz,h,sub_self] at E
      exact ((two_unit hp po).map f).ne_zero E.symm
    exact Or.inl (sub_eq_zero.mp (u.mul_left_inj.mp (by simpa using H)))
  · have u := unit_of_red hp h
    exact Or.inr (eq_neg_of_add_eq_zero_left (u.mul_right_inj.mp (by simpa using H)))

private theorem ratio_compare {A : Type*} [CommRing A] (f : G →+* A) {Q : G}
    {t c : A} (u : IsUnit (f (star Q))) (ht : t*f (star Q)=f Q)
    (h : PM (f (Q^8)) (c*f (star (Q^8)))) : PM (t^8) c := by
  rw [ratio_pow f ht 8] at h
  exact pm_cancel (by simpa only [star_pow,map_pow] using u.pow 8) h

/-- The one-to-two comparison forces a fourth-power residue condition,
and an eighth-power condition when the modulus is one modulo sixteen. -/
theorem skew_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (p4 : p%4=1) {Q : G} (NQ : normZ Q=q)
    (f : G →+* ZMod (p^2)) (h : Skew f Q) : SkewPrime p := by
  let : Fact p.Prime := ⟨hp⟩
  have po : p%2=1 := by omega
  have extract {V : G} (NV : normZ V=q)
      (rel : PM (f (V^8)) (2*f (star (V^8)))) :
      ∃ t : ZMod (p^2), IsUnit t ∧ PM (t^8) 2 := by
    obtain ⟨u,v⟩ := norm_units hp hq pq NV f
    obtain ⟨t,ht⟩ := unit_ratio v
    exact ⟨t,isUnit_of_mul_isUnit_left (ht ▸ u),ratio_compare f v ht rel⟩
  obtain ⟨t,tu,H⟩ := h.elim (extract NQ)
    (fun E => extract (V:=star Q) ((normZ_star Q).trans NQ)
      (by simpa only [star_pow,star_star] using E))
  let a := reduction p t
  have anz : a≠0 := (tu.map (reduction p)).ne_zero
  have R : PM (a^8) (2:ZMod p) := by
    rcases H with E | E
    · exact Or.inl (by simpa only [a,map_pow,map_ofNat] using congrArg (reduction p) E)
    · exact Or.inr (by simpa only [a,map_pow,map_neg,map_ofNat] using congrArg (reduction p) E)
  have p8 : p%8=1 := by
    rcases R with E | E
    · have r := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mp
        (show IsSquare (2:ZMod p) from ⟨a^4,by rw [←pow_two,←pow_mul]; exact E.symm⟩)
      omega
    · have r := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mp
        (show IsSquare (-2:ZMod p) from ⟨a^4,by rw [←pow_two,←pow_mul]; exact E.symm⟩)
      omega
  have power (n : ℕ) (even : Even n) (multiple : p-1 ∣ 8*n) : (2:ZMod p)^n=1 := by
    have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one anz)
    have E : (a^8)^n=1 := by
      rw [←pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp (d.trans multiple)
    rcases R with A | A
    · rwa [A] at E
    · rwa [A,even.neg_pow] at E
  exact ⟨p8,power ((p-1)/4) ⟨(p-1)/8,by omega⟩ ⟨2,by omega⟩,
    fun h16 => power ((p-1)/8) ⟨(p-1)/16,by omega⟩ ⟨1,by omega⟩⟩

private theorem axes_of_power {q n : ℕ} (hq : q.Prime) (qo : q%2=1)
    {Q : G} (NQ : normZ Q=q) (pos : 0<n) : (Q^n).re≠0 ∧ (Q^n).im≠0 := by
  apply EFEComposite.pow_off_axes
    (by simpa using FullPrime.primitive_gaussian_power hq qo NQ 1) _ _ pos
  · rw [NQ]; exact_mod_cast Nat.odd_iff.mpr qo
  · rw [NQ]; exact_mod_cast hq.one_lt

/-- Both assignments of the doubled coefficient give a strict norm bound. -/
theorem skew_height {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p4 : p%4=1)
    (qo : q%2=1) {Q : G} (NQ : normZ Q=q)
    (f : G →+* ZMod (p^2)) (H : Skew f Q) : 6*(p:ℤ)^2 < (q:ℤ)^8 := by
  by_contra! h
  have p5 : 5≤p := by have := hp.two_le; omega
  have po : p%2=1 := by omega
  have norm : normZ (Q^8)=((q:ℤ)^4)^2 := by rw [normZ_pow,NQ,←pow_mul]
  have odd : Odd ((q:ℤ)^4) := (show Odd (q:ℤ) by exact_mod_cast Nat.odd_iff.mpr qo).pow
  have axes := axes_of_power hq qo NQ (by decide : 0<8)
  have h' : ((q:ℤ)^4)^2≤6*(p:ℤ)^2 := by simpa only [←pow_mul,Nat.reduceMul] using h
  rcases H with E | E
  · exact StageSeven.no_small_skew_component hp p5 po f (z:=star (Q^8)) odd
      ((normZ_star _).trans norm) ⟨axes.1,by rw [Zsqrtd.im_star]; exact neg_ne_zero.mpr axes.2⟩
      (by simpa only [star_star] using E) h'
  · exact StageSeven.no_small_skew_component hp p5 po f odd norm axes E h'

private theorem pure_fourth_height {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (po : p%2=1) (qo : q%2=1) {Q : G} (NQ : normZ Q=q)
    (f : G →+* ZMod (p^2)) {t} (ht : t*f (star Q)=f Q) (t4 : t^4=1) :
    (p:ℤ)^4≤2*(q:ℤ) := by
  have H : PM (t^2) 1 := square_pm_one hp po (by rwa [←pow_mul])
  have E := ratio_pow f ht 2
  have D : PM (f (Q^2)) (f (star (Q^2))) := by
    rcases H with a | b
    · exact Or.inl (by rw [E,a,one_mul])
    · exact Or.inr (by rw [E,b,neg_one_mul])
  have free : ¬(p:ℤ)∣normZ Q := by
    rw [NQ]
    intro h
    exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast h))
  simpa only [NQ] using edge_height hp po free
    (axes_of_power hq qo NQ (by decide : 0<2)) (diff_coords hp po f D)

private theorem pure_fourth_of_residue {p : ℕ} (hp : p.Prime) (p4 : p%4=1)
    (p8 : p%8≠1) {t : ZMod (p^2)} (tu : IsUnit t) (h : PM (t^8) 1) :
    t^4=1 := by
  let : Fact p.Prime := ⟨hp⟩
  have po : p%2=1 := by omega
  let f := reduction p
  let a := f t
  have an : a≠0 := (tu.map f).ne_zero
  have h16 : t^16=1 := by
    rw [show 16=8*2 by decide,pow_mul]
    rcases h with E | E <;> norm_num [E]
  have E16 : a^16=1 := by simpa [a] using congrArg f h16
  have D := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one an)
  obtain ⟨k,hk,E⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show orderOf a ∣ 2^4 from orderOf_dvd_of_pow_eq_one E16)
  have L : k≤2 := by
    by_contra! l
    have h8 : 8 ∣ p-1 := (show 2^3∣2^k from pow_dvd_pow 2 l).trans (E ▸ D)
    omega
  have a4 : a^4=1 := orderOf_dvd_iff_pow_eq_one.mp
    (show orderOf a ∣ 2^2 by rw [E]; exact pow_dvd_pow 2 L)
  have neg : (-1:ZMod p)≠1 := by
    intro N
    have z : (2:ZMod p)=0 := by linear_combination -N
    apply ((two_unit hp po).map f).ne_zero
    rwa [map_ofNat]
  have t8 : t^8=1 := h.resolve_right (fun N => neg (by
    have E := congrArg f N
    simp only [map_pow,map_neg,map_one,←show a=f t from rfl] at E
    rw [show a^8=(a^4)^2 by rw [←pow_mul],a4,one_pow] at E
    exact E.symm))
  have T : PM (t^4) 1 := square_pm_one hp po (by rwa [←pow_mul])
  exact T.resolve_right (fun N => neg (by
    have E := congrArg f N
    simpa only [map_pow,map_neg,map_one,←show a=f t from rfl,a4] using E.symm))

/-- The pure side of a mixed comparison cannot have a fourth-power ratio
equal to one. In particular its prime is also one modulo eight. -/
theorem mixed_pure_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (p4 : p%4=1) (q4 : q%4=1) {P Q : G} (NP : normZ P=p) (NQ : normZ Q=q)
    (f : G →+* ZMod (p^2)) (g : G →+* ZMod (q^2))
    (pure : PM (f (Q^8)) (f (star (Q^8)))) (skew : Skew g P) :
    p%8=1 ∧ ∀ t, t*f (star Q)=f Q → t^4≠1 := by
  have po : p%2=1 := by omega
  have qo : q%2=1 := by omega
  have skewB := skew_height hq hp q4 po NP g skew
  have avoid {t} (ht : t*f (star Q)=f Q) (t4 : t^4=1) : False := by
    have low := pure_fourth_height hp hq pq po qo NQ f ht t4
    have D := (sq_le_sq₀ (by positivity : 0≤(p:ℤ)^4) (by positivity : 0≤2*(q:ℤ))).mpr low
    rw [←pow_mul,show 4*2=8 by decide] at D
    nlinarith only [skewB,D,sq_nonneg (q:ℤ)]
  refine ⟨?_,fun _ ht => avoid ht⟩
  by_contra np8
  obtain ⟨u,v⟩ := norm_units hp hq pq NQ f
  obtain ⟨t,ht⟩ := unit_ratio v
  have h := ratio_compare f v ht (by simpa using pure : PM (f (Q^8)) (1*f (star (Q^8))))
  exact avoid ht (pure_fourth_of_residue hp p4 np8 (isUnit_of_mul_isUnit_left (ht ▸ u)) h)

#print axioms skew_prime
#print axioms skew_height
#print axioms mixed_pure_prime
end ThreePrimeResidual.SharedEdge

