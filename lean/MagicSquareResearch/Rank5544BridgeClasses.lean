import MagicSquareResearch.Rank5544BridgeCovers

/-! Independent isogeny projections using the other two rational roots.
The prime-power chart and divisor arguments below are the private arithmetic
lemmas of Corner5544, specialized by new tests for these two projections. -/

namespace MagicSquareRank5544

open MagicSquareCorner5544 MagicSquareDescent195

private theorem chart_of_unit {R : Type*} [CommRing R] {d f e r s n : R}
    (hu : IsUnit s) (eq : n ^ 2 = d * r ^ 4 + f * r ^ 2 * s ^ 2 + e * s ^ 4) :
    ∃ x v : R, v ^ 2 = d * x ^ 4 + f * x ^ 2 + e := by
  obtain ⟨u, rfl⟩ := hu
  let t : R := ↑u⁻¹
  have ht : (u : R) * t = 1 := Units.mul_inv u
  refine ⟨r * t, n * t ^ 2, ?_⟩
  calc
    _ = n ^ 2 * t ^ 4 := by ring
    _ = d * (r * t) ^ 4 + f * (r * t) ^ 2 * ((u : R) * t) ^ 2 + e * ((u : R) * t) ^ 4 := by rw [eq]; ring
    _ = _ := by simp [ht]

theorem int_unit_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ)
    {r : ℤ} (h : ¬(p : ℤ) ∣ r) : IsUnit (r : ZMod (p ^ k)) := by
  have nd : ¬p ∣ r.natAbs := by
    intro hd
    exact h (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
  have cp := ((hp.coprime_iff_not_dvd.mpr nd).symm).pow_right k
  have u := (ZMod.isUnit_iff_coprime _ _).mpr cp
  by_cases hr : 0 ≤ r
  · have eq := Int.natAbs_of_nonneg hr
    have e : (r.natAbs : ZMod (p ^ k)) = r := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod (p ^ k))) eq
    rwa [e] at u
  · have eq : ((r.natAbs : ℕ) : ℤ) = -r := by omega
    have e : (r.natAbs : ZMod (p ^ k)) = -(r : ZMod (p ^ k)) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ZMod (p ^ k))) eq
    rw [e] at u
    simpa only [neg_neg] using u.neg

private theorem quartic_charts {p : ℕ} (hp : p.Prime) (k : ℕ) {d f e : ℤ}
    (h : Quartic d f e) :
    (∃ x v : ZMod (p ^ k), v ^ 2 = (d : ZMod (p ^ k)) * x ^ 4 + (f : ZMod (p ^ k)) * x ^ 2 + e) ∨
    (∃ x v : ZMod (p ^ k), v ^ 2 = (e : ZMod (p ^ k)) * x ^ 4 + (f : ZMod (p ^ k)) * x ^ 2 + d) := by
  obtain ⟨r, s, n, cp, eq⟩ := h
  have eq' : (n : ZMod (p ^ k)) ^ 2 =
      (d : ZMod (p ^ k)) * (r : ZMod (p ^ k)) ^ 4 +
      (f : ZMod (p ^ k)) * (r : ZMod (p ^ k)) ^ 2 * (s : ZMod (p ^ k)) ^ 2 +
      (e : ZMod (p ^ k)) * (s : ZMod (p ^ k)) ^ 4 := by
    have h := congrArg (fun t : ℤ => (t : ZMod (p ^ k))) eq
    change ((n ^ 2 : ℤ) : ZMod (p ^ k)) = ((d * r ^ 4 + f * r ^ 2 * s ^ 2 + e * s ^ 4 : ℤ) : ZMod (p ^ k)) at h
    push_cast at h
    exact h
  by_cases hs : (p : ℤ) ∣ s
  · have hr : ¬(p : ℤ) ∣ r := by
      intro hr
      have u := cp.isUnit_of_dvd' hr hs
      have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (isUnit_iff_dvd_one.mp u)
      have := hp.two_le
      omega
    refine Or.inr (chart_of_unit (r := (s : ZMod (p ^ k))) (n := (n : ZMod (p ^ k)))
      (int_unit_prime_power hp k hr) ?_)
    linear_combination eq'
  · exact Or.inl (chart_of_unit (int_unit_prime_power hp k hs) eq')

private def squareBits (m mask : ℕ) : Prop :=
  ∀ n : Fin m, mask.testBit (n.val ^ 2 % m) = true

private def chart (m mask : ℕ) (d f e : ℤ) : Bool :=
  (List.range m).any fun x =>
    mask.testBit ((d * (x : ℤ) ^ 4 + f * (x : ℤ) ^ 2 + e) % (m : ℤ)).toNat

private def localTest (m mask : ℕ) (d f e : ℤ) : Bool :=
  chart m mask d f e || chart m mask e f d

private theorem chart_true {m mask : ℕ} [NeZero m] (hs : squareBits m mask)
    {d f e : ℤ} {x v : ZMod m}
    (h : v ^ 2 = (d : ZMod m) * x ^ 4 + (f : ZMod m) * x ^ 2 + e) :
    chart m mask d f e = true := by
  apply List.any_eq_true.mpr
  refine ⟨x.val, List.mem_range.mpr (ZMod.val_lt x), ?_⟩
  let n : ℤ := d * (x.val : ℤ) ^ 4 + f * (x.val : ℤ) ^ 2 + e
  have eq : (n : ZMod m) = v ^ 2 := by
    dsimp [n]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using h.symm
  have hv : (v ^ 2).val = v.val ^ 2 % m := by
    have hv' : (v ^ 2 : ZMod m) = ((v.val ^ 2 : ℕ) : ZMod m) := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [hv', ZMod.val_natCast]
  change mask.testBit (n % (m : ℤ)).toNat = true
  rw [← ZMod.val_intCast n, Int.toNat_natCast, eq, hv]
  exact hs ⟨v.val, ZMod.val_lt v⟩

private theorem local_true {p k mask : ℕ} (hp : p.Prime) (hs : squareBits (p ^ k) mask)
    {d f e : ℤ} (h : Quartic d f e) : localTest (p ^ k) mask d f e = true := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases quartic_charts hp k h with ⟨x, v, eq⟩ | ⟨x, v, eq⟩
  · simp [localTest, chart_true hs eq]
  · simp [localTest, chart_true hs eq]

private def divisors : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => divisors ps ++ (divisors ps).map (p * ·)

private theorem list_dvd_mem : ∀ (ps : List ℕ), (∀ p ∈ ps, Nat.Prime p) →
    ∀ d : ℕ, d ∣ ps.prod → d ∈ divisors ps
  | [], _, d, h => by simpa [divisors] using Nat.dvd_one.mp h
  | p :: ps, hp, d, h => by
    have pp := hp p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    change d ∣ p * ps.prod at h
    simp only [divisors, List.mem_append, List.mem_map]
    by_cases hd : p ∣ d
    · obtain ⟨r, rfl⟩ := hd
      exact Or.inr ⟨r, list_dvd_mem ps hps r (Nat.dvd_of_mul_dvd_mul_left pp.pos h), rfl⟩
    · exact Or.inl (list_dvd_mem ps hps d ((pp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h))

private theorem divisor_list {d b : ℤ} {ps : List ℕ} {k : ℕ} (hk : k ≠ 0)
    (hs : Squarefree d) (hd : d ∣ b) (hb : b ∣ ((ps.prod : ℕ) : ℤ) ^ k)
    (hp : ∀ p ∈ ps.toFinset, Nat.Prime p) : d.natAbs ∈ divisors ps := by
  have hh := (hs.dvd_pow_iff_dvd hk).mp (hd.trans hb)
  exact list_dvd_mem ps (by simpa using hp) _ (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh)


abbrev E1 : ℤ := 2175183219209
abbrev E2 : ℤ := 58081025406250

private def psK : List ℕ := [7,11,13,41,61,73,113,769]
private def psL : List ℕ := [2,5,7,11,17,61,73,113]
def kvals : List ℕ := [1,511,671,769,791,1001,5551,8249,10439,16159,57889,89609,342881,392959,515999,530761,608279,769769,4268719,5535079,6343481,8027591,8257249,12426271,44516641,45790199,68909321,263675489,408155209,4256475751,6349824481,35212663031]
def lvals : List ℤ := [-77491106,-38745553,-15425630,-12889910,-7712815,-6444955,-5031890,-2515945,-1963262,-1640534,-981631,-820267,-685762,-342881,-136510,-114070,-68255,-57035,-44530,-22265,-17402,-17374,-14518,-8701,-8687,-7259,-1130,-565,-154,-77,-10,-5,1,2,113,226,385,770,4453,8906,11407,13651,22814,27302,36295,43435,43505,72590,86870,87010,503189,1006378,1288991,1542563,1714405,2577982,3085126,3428810,4101335,4908155,8202670,9816310,193727765,387455530]

private def ktest (d : ℤ) := localTest 16 531 d (2*E1-E2) (E1*(E1-E2)/d) &&
  localTest 5 19 d (2*E1-E2) (E1*(E1-E2)/d) &&
  localTest 17 107287 d (2*E1-E2) (E1*(E1-E2)/d)
private def residueTest (p mask : ℕ) (d : ℤ) := mask.testBit (d % (p:ℤ)).toNat

/-- At these primes the two roots other than f coincide. The quartic becomes
a square times its leading coefficient. -/
private theorem repeated_root_test {p mask : ℕ} (hp : p.Prime) (bits : squareBits p mask)
    (ez : (E1:ZMod p)=0) (fn : (E2:ZMod p) ≠ 0) (sf : IsSquare (-(E2:ZMod p)))
    {d : ℤ} (hd : d ∣ E2*(E2-E1)) (h : Quartic d (2*E2-E1) (E2*(E2-E1)/d)) :
    residueTest p mask d = true := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,s,n,cp,eq⟩ := h
  have ii : d*n^2 = (d*r^2+E2*s^2)^2-E1*s^2*(d*r^2+E2*s^2) := by
    linear_combination d*eq+s^4*(Int.ediv_mul_cancel hd)
  have red := congrArg (fun z : ℤ => (z:ZMod p)) ii
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_add] at red
  change (d:ZMod p)*(n:ZMod p)^2=((d:ZMod p)*(r:ZMod p)^2+(E2:ZMod p)*(s:ZMod p)^2)^2 -
    (E1:ZMod p)*(s:ZMod p)^2*((d:ZMod p)*(r:ZMod p)^2+(E2:ZMod p)*(s:ZMod p)^2) at red
  rw [ez,zero_mul,zero_mul,sub_zero] at red
  have prim : (r:ZMod p) ≠ 0 ∨ (s:ZMod p) ≠ 0 := by
    by_contra! h
    have hu := cp.isUnit_of_dvd'
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2)
    have hdiv := isUnit_iff_dvd_one.mp hu
    have : p ∣ 1 := by exact_mod_cast hdiv
    exact hp.not_dvd_one this
  have dsq : IsSquare (d:ZMod p) := by
    by_cases nn : (n:ZMod p) = 0
    · rw [nn,zero_pow (by decide : 2 ≠ 0),mul_zero] at red
      have z := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp red.symm
      have rr : (r:ZMod p) ≠ 0 := by
        intro er
        have ss := prim.resolve_left (by simpa using er)
        rw [er,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at z
        exact mul_ne_zero fn (pow_ne_zero _ ss) z
      obtain ⟨c,ec⟩ := sf.exists_sq
      refine (isSquare_iff_exists_sq _).mpr ⟨c*(s:ZMod p)/r,?_⟩
      field_simp
      linear_combination z+(s:ZMod p)^2*ec
    · refine (isSquare_iff_exists_sq _).mpr ⟨((d:ZMod p)*(r:ZMod p)^2+(E2:ZMod p)*(s:ZMod p)^2)/n,?_⟩
      rw [div_pow]
      exact (eq_div_iff (pow_ne_zero _ nn)).mpr red
  obtain ⟨u,eu⟩ := dsq.exists_sq
  change mask.testBit (d % (p:ℤ)).toNat = true
  rw [←ZMod.val_intCast d,Int.toNat_natCast,eu]
  have uu : u^2 = ((u.val^2:ℕ):ZMod p) := by simp
  rw [uu,ZMod.val_natCast]
  exact bits ⟨_,ZMod.val_lt u⟩

private def ltest (d : ℤ) := residueTest 41 1870503675703 d &&
  residueTest 769 3078690754209139911544732682417515963188243735669974596585026663852901407704893616447705925830179175615796634279958246010356809715073181784725086757346996230455467505304722613811204696432848209159001184737783836328575084150751467391 d &&
  localTest 343 3103898225380264102819762530551544826373304096601331058646719636881507695479798350112339031172325935895 d (2*E2-E1) (E2*(E2-E1)/d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem kaudit : (divisors psK).all (fun n =>
    (!ktest n || kvals.contains n) && (!ktest (-(n:ℤ)) || kvals.contains n)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem laudit : (divisors psL).all (fun n =>
    (!ltest n || lvals.contains (n:ℤ)) && (!ltest (-(n:ℤ)) || lvals.contains (-(n:ℤ)))) = true := by
  decide +kernel

private theorem passK {d : ℤ} (hs : Squarefree d) (hd : d ∣ E1*(E1-E2))
    (hq : Quartic d (2*E1-E2) (E1*(E1-E2)/d)) :
    d.natAbs ∈ kvals := by
  have mem := divisor_list (ps:=psK) (k:=16) (by decide) hs hd (by decide +kernel)
    (by decide +kernel : ∀ p ∈ psK.toFinset, Nat.Prime p)
  have q0 := local_true (p:=2) (k:=4) (by decide +kernel)
    (by unfold squareBits; decide +kernel : squareBits (2^4) 531) hq
  have q1 := local_true (p:=5) (k:=1) (by decide +kernel)
    (by unfold squareBits; decide +kernel : squareBits (5^1) 19) hq
  have q2 := local_true (p:=17) (k:=1) (by decide +kernel)
    (by unfold squareBits; decide +kernel : squareBits (17^1) 107287) hq
  have yes : ktest d = true := by
    change (localTest (2^4) 531 d (2*E1-E2) (E1*(E1-E2)/d) && localTest (5^1) 19 d (2*E1-E2) (E1*(E1-E2)/d) && localTest (17^1) 107287 d (2*E1-E2) (E1*(E1-E2)/d)) = true
    simp only [Bool.and_eq_true]
    exact ⟨⟨q0,q1⟩,q2⟩
  have result := List.all_eq_true.mp kaudit _ mem
  simp only [Bool.and_eq_true] at result
  by_cases hp : 0 ≤ d
  · have eq := Int.natAbs_of_nonneg hp
    have q := result.1
    rw [eq,yes] at q
    simpa using q
  · have eq : -(d.natAbs:ℤ) = d := by omega
    have q := result.2
    rw [eq,yes] at q
    simpa using q

private theorem passL {d : ℤ} (hs : Squarefree d) (hd : d ∣ E2*(E2-E1))
    (hq : Quartic d (2*E2-E1) (E2*(E2-E1)/d)) :
    d ∈ lvals := by
  have mem := divisor_list (ps:=psL) (k:=16) (by decide) hs hd (by decide +kernel)
    (by decide +kernel : ∀ p ∈ psL.toFinset, Nat.Prime p)
  have q0 := local_true (p:=7) (k:=3) (by decide +kernel)
    (by unfold squareBits; decide +kernel : squareBits (7^3) 3103898225380264102819762530551544826373304096601331058646719636881507695479798350112339031172325935895) hq
  have q1 := repeated_root_test (p:=41) (mask:=1870503675703) (by decide) (by unfold squareBits; decide +kernel)
    (by decide) (by decide) (by decide +kernel) hd hq
  have q2 := repeated_root_test (p:=769) (mask:=3078690754209139911544732682417515963188243735669974596585026663852901407704893616447705925830179175615796634279958246010356809715073181784725086757346996230455467505304722613811204696432848209159001184737783836328575084150751467391) (by decide +kernel) (by unfold squareBits; decide +kernel)
    (by decide) (by decide) (by decide +kernel) hd hq
  have yes : ltest d = true := by
    simp only [ltest,Bool.and_eq_true]
    exact ⟨⟨q1,q2⟩,q0⟩
  have result := List.all_eq_true.mp laudit _ mem
  simp only [Bool.and_eq_true] at result
  by_cases hp : 0 ≤ d
  · have eq := Int.natAbs_of_nonneg hp
    have q := result.1
    rw [eq,yes] at q
    simpa using q
  · have eq : -(d.natAbs:ℤ) = d := by omega
    have q := result.2
    rw [eq,yes] at q
    simpa using q

/-- The other two factors of a point have one of 64 signed classes each. -/
theorem other_classes {x y : ℚ} (h : OnCurve x y) (hy : y ≠ 0) :
    ∃ k l : ℤ, k.natAbs ∈ kvals ∧ l ∈ lvals ∧ Squarefree k ∧ Squarefree l ∧
      ∃ r s : ℚ, x-e = (k:ℚ)*r^2 ∧ x-f = (l:ℚ)*s^2 := by
  have hn : x*(x-e)*(x-f) ≠ 0 := h ▸ pow_ne_zero _ hy
  have xe := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have xf := (mul_ne_zero_iff.mp hn).2
  unfold OnCurve at h
  obtain ⟨k,sk,dk,qk,r,hr⟩ := quartic_of_point (a:=2*E1-E2) (b:=E1*(E1-E2)) (y:=y) xe
    (by norm_num [E1,E2,e,f] at h ⊢; linear_combination h)
  obtain ⟨l,sl,dl,ql,s,hs⟩ := quartic_of_point (a:=2*E2-E1) (b:=E2*(E2-E1)) (y:=y) xf
    (by norm_num [E1,E2,e,f] at h ⊢; linear_combination h)
  exact ⟨k,l,passK sk dk qk,passL sl dl ql,sk,sl,r,s,hr,hs⟩

#print axioms other_classes

end MagicSquareRank5544

