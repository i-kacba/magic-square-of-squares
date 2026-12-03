import MagicSquareResearch.EFEExceptionalJoint
import MagicSquareResearch.ThreePrimeResidualAuditStageOne

/-! Local exclusions of the two EEE rows in the published sixteen-row list. -/
namespace ThreePrimeResidual.MagicNumbers
open Audit EFEExceptional

inductive EEE where
  | square | fourth
  deriving DecidableEq

def EEE.name : EEE → String
  | .square => "I2:0000/010*/011*"
  | .fourth => "I2:0000/01*0/01*1"

def eeeColumn (m : EEE) (a b c : G) : Fin 4 → G :=
  ![(star a)^4*(star b)^2*(star c)^2, (star a)^4*b^2*c^2,
    a*(star a)^3*(match m with | .square => (star b)^2*c^2 | .fourth => b*star b*(c*star c)),
    (star a)^4*(match m with | .square => b*star b*(c*star c) | .fourth => (star b)^2*c^2)]

theorem eee_namedWord (m : EEE) (a b c : G) :
    namedWord m.name a b c = eeeColumn m a b c := by
  have E : namedWeights m.name =
      ![![-2,-2,-1,-2], (match m with | .square => ![-1,1,-1,0] | .fourth => ![-1,1,0,-1]),
        (match m with | .square => ![-1,1,1,0] | .fourth => ![-1,1,0,1])] := by
    funext i j
    cases m <;> fin_cases i <;> fin_cases j <;> decide +kernel
  funext j
  fin_cases j <;> cases m <;>
    norm_num [namedWord,E,eeeColumn,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem scale {R : Type*} [CommRing R] {k a b c d : R}
    (hk : IsUnit k) (o : Orientation) (h : Signed o (k*a) (k*b) (k*c) (k*d)) :
    Signed o a b c d := by
  rcases h with ⟨hc,hd⟩
  constructor <;> apply (hk.mul_right_inj).mp
  · linear_combination hc
  · linear_combination hd

private theorem killed {R : Type*} [CommRing R] {z : R} (h : z^2=0) :
    z^4=0 ∧ z^6=0 ∧ z^8=0 := by
  constructor
  · rw [show 4=2*2 by decide,pow_mul,h]; norm_num
  constructor
  · rw [show 6=2*3 by decide,pow_mul,h]; norm_num
  · rw [show 8=2*4 by decide,pow_mul,h]; norm_num

set_option linter.unusedSimpArgs false in
private theorem at_p {p : ℕ} {a b c : G} (P : Component p a) (m : EEE) (o : Orientation)
    (h : let w := eeeColumn m a b c
         Signed o (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)))
    (ub : IsUnit (P.f (star b))) (uc : IsUnit (P.f (star c)))
    {x y : ZMod (p^2)} (hx : x*P.f (star b)=P.f b) (hy : y*P.f (star c)=P.f c) :
    Signed o 1 ((x*y)^4) 0 (match m with | .square => (x*y)^2 | .fourth => y^4) := by
  let k := P.f (star a)^8*P.f (star b)^4*P.f (star c)^4
  have hK : IsUnit k := ((P.other.pow 8).mul (ub.pow 4)).mul (uc.pow 4)
  have ⟨_,h6,h8⟩ := killed P.kill
  have hh := signed_diff o h P.f
  apply scale hK
  cases m <;> convert hh using 1 <;> dsimp only [k] <;>
    simp only [eeeColumn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,
      Nat.reduceMul] <;>
    (try simp only [P.kill,h6,h8,←hx,←hy,mul_pow,mul_zero,zero_mul,sub_zero]) <;> ring

private theorem lower_relation {s : ℕ} {a v b : G} (S : Component s v) (o : Orientation)
    (ua : IsUnit (S.f (star a))) (ub : IsUnit (S.f (star b)))
    {u : ZMod (s^2)} (hu : u*S.f (star a)=S.f a)
    (h : diff S.f (a*(star a)^3*(b*star b*(v*star v))) =
      (o.eps : ZMod (s^2))*(diff S.f ((star a)^4*(star b)^2*(star v)^2) +
        (o.delta : ZMod (s^2))*diff S.f ((star a)^4*b^2*v^2))) :
    u^8=(o.delta : ZMod (s^2)) := by
  let k := S.f (star a)^8*S.f (star b)^4*S.f (star v)^4
  have hk : IsUnit k := ((ua.pow 8).mul (ub.pow 4)).mul (S.other.pow 4)
  simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul,
    S.kill,mul_zero,zero_mul,sub_self] at h
  simp only [←hu,mul_pow] at h
  have hz : (o.eps:ZMod (s^2))*(1-(o.delta:ZMod (s^2))*u^8)=0 := by
    apply hk.mul_right_inj.mp
    dsimp [k]
    linear_combination -h
  have es := sign_sq (R:=ZMod (s^2)) o.eps o.eps_sq
  have ds := sign_sq (R:=ZMod (s^2)) o.delta o.delta_sq
  have hz' : 1-(o.delta:ZMod (s^2))*u^8=0 := by
    linear_combination (o.eps:ZMod (s^2))*hz-(1-(o.delta:ZMod (s^2))*u^8)*es
  linear_combination -(o.delta:ZMod (s^2))*hz'-u^8*ds

private theorem sign_cases {z : ℤ} (hz : z^2=1) : z=1 ∨ z= -1 := by
  have f : (z-1)*(z+1)=0 := by linear_combination hz
  rcases mul_eq_zero.mp f with f|f <;> omega

private theorem prime_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    ¬ (p:ℤ) ∣ (q:ℤ) := by
  intro h
  have hn : p∣q := by exact_mod_cast h
  exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hn)

private theorem fourth_pm {s : ℕ} (hs : s.Prime) (so : s%2=1)
    {x : ZMod (s^2)} (hx : x^4=1) : PM (x^2) 1 := by
  let : Fact s.Prime := ⟨hs⟩
  let : NeZero (s^2) := ⟨pow_ne_zero _ hs.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self s (by decide : 2≠0)) (ZMod s)
  have lift_unit (z : ZMod (s^2)) (hz : f z≠0) : IsUnit z := by
    have H : (z.val : ZMod s)≠0 := by
      simpa only [f,ZMod.natCast_val,ZMod.castHom_apply] using hz
    have hnd : ¬s ∣ z.val := fun d => H ((ZMod.natCast_eq_zero_iff ..).2 d)
    simpa [ZMod.cast_id] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (by decide) (a:=z.val)).2 hnd
  have product : (x^2-1)*(x^2+1)=0 := by linear_combination hx
  by_cases hn : f (x^2-1)=0
  · have u : IsUnit (x^2+1) := by
      apply lift_unit
      intro hk
      have hsum : f (x^2+1)-f (x^2-1)=f 2 := by rw [←map_sub]; congr 1; ring
      rw [hk,hn,map_ofNat,sub_zero] at hsum
      exact ((two_unit hs so).map f).ne_zero (by simpa only [map_ofNat] using hsum.symm)
    exact Or.inl (sub_eq_zero.mp (u.mul_left_inj.mp (by simpa using product)))
  · have u := lift_unit _ hn
    exact Or.inr (eq_neg_of_add_eq_zero_left (u.mul_right_inj.mp (by simpa using product)))

private theorem height_fourth {s : ℕ} (hs : s.Prime) (so : s%2=1)
    (f : G →+* ZMod (s^2)) {z : G} (free : ¬(s:ℤ) ∣ normZ z)
    (axes : (z^2).re≠0 ∧ (z^2).im≠0) {u : ZMod (s^2)} (hu : u*f (star z)=f z)
    (h4 : u^4=1) : (s:ℤ)^4 ≤ 2*normZ z := by
  apply edge_height hs so free axes (diff_coords hs so f _)
  rw [ratio_pow f hu 2]
  rcases fourth_pm hs so h4 with H|H <;> simp [H,PM]

private theorem joint_dvd {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (qr : q≠r)
    {z : ℤ} (Q : (↑(q^2):ℤ) ∣ z) (R : (↑(r^2):ℤ) ∣ z) :
    (↑((q*r)^2):ℤ) ∣ z := by
  have Q' := Int.natAbs_dvd_natAbs.mpr Q
  have R' := Int.natAbs_dvd_natAbs.mpr R
  rw [Int.natAbs_natCast] at Q' R'
  have z' := (Nat.coprime_pow_primes 2 2 hq hr qr).mul_dvd_of_dvd_of_dvd Q' R'
  apply Int.natAbs_dvd_natAbs.mp
  simpa only [Int.natAbs_natCast,mul_pow] using z'


/-- The square row is impossible already at the distinguished prime squared. -/
theorem square_no_layout {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (p5 : 5≤p) (po : p%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    let w := namedWord EEE.square.name a b c
    ¬ Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)) := by
  dsimp only
  rw [eee_namedWord]
  intro h
  obtain ⟨o,ho⟩ := signed_layout h
  obtain ⟨P⟩ := component hp po na
  have ub := (norm_units hp hq pq nb P.f).2
  have uc := (norm_units hp hr pr nc P.f).2
  obtain ⟨x,hx⟩ := unit_ratio ub
  obtain ⟨y,hy⟩ := unit_ratio uc
  obtain ⟨h4,h2⟩ := sum_edge_zero o (at_p P .square o ho ub uc hx hy)
  change (x*y)^2 = _ at h2
  have e : (4 : ZMod (p^2)) = -(o.delta : ZMod (p^2)) := by
    calc
      _ = (2*(o.eta : ZMod (p^2)))^2 := by rw [mul_pow,sign_sq o.eta o.eta_sq,mul_one]; norm_num
      _ = (x*y)^4 := by rw [←h2,←pow_mul]
      _ = _ := h4
  have notzero (n : ℕ) (hn : 0<n) (small : n<25) : (n : ZMod (p^2))≠0 := by
    intro hz
    have dvd := (ZMod.natCast_eq_zero_iff ..).mp hz
    have le := Nat.le_of_dvd hn dvd
    nlinarith
  rcases sign_cases o.delta_sq with d|d
  · apply notzero 5 (by decide) (by decide)
    push_cast
    rw [d,Int.cast_one] at e
    linear_combination e
  · apply notzero 3 (by decide) (by decide)
    push_cast
    rw [d,Int.cast_neg,Int.cast_one,neg_neg] at e
    linear_combination e

/-- The fourth-power row is excluded by two lower split components and
the primitive grid's distinguished-prime balance. -/
theorem fourth_no_layout {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (p5 : 5≤p)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (balance : (p:ℤ)^4 < 3*((q:ℤ)*(r:ℤ))^2) :
    let w := namedWord EEE.fourth.name a b c
    ¬ Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)) := by
  dsimp only
  rw [eee_namedWord]
  intro h
  obtain ⟨o,ho⟩ := signed_layout h
  obtain ⟨P⟩ := component hp po na
  obtain ⟨Q⟩ := component hq qo nb
  obtain ⟨R⟩ := component hr ro nc
  have uqa := (norm_units hq hp pq.symm na Q.f).2
  have uqc := (norm_units hq hr qr nc Q.f).2
  have ura := (norm_units hr hp pr.symm na R.f).2
  have urb := (norm_units hr hq qr.symm nb R.f).2
  obtain ⟨u,hu⟩ := unit_ratio uqa
  obtain ⟨v,hv⟩ := unit_ratio ura
  have U := lower_relation Q o uqa uqc hu (by
    have c0 : (star a)^4*(star c)^2*(star b)^2 = eeeColumn .fourth a b c 0 := by
      simp [eeeColumn] <;> ring
    have c1 : (star a)^4*c^2*b^2 = eeeColumn .fourth a b c 1 := by
      simp [eeeColumn] <;> ring
    have e2 : a*(star a)^3*(c*star c*(b*star b)) = eeeColumn .fourth a b c 2 := by
      change _ = a*(star a)^3*(b*star b*(c*star c))
      ring
    rw [c0,c1,e2]
    exact (signed_diff o ho Q.f).1)
  have V := lower_relation R o ura urb hv (signed_diff o ho R.f).1
  have axes4 : ((a^2)^2).re≠0 ∧ ((a^2)^2).im≠0 := by
    simpa using AuditStageOne.axes_of_factor hp (w:=1) P 2 (by decide) (by simp)
  have axes8 : ((a^2)^4).re≠0 ∧ ((a^2)^4).im≠0 := by
    simpa [←pow_mul] using AuditStageOne.axes_of_factor hp (w:=1) P 4 (by decide) (by simp)
  have normA : normZ (a^2) = ((p^2 : ℕ):ℤ) := by simp [normZ_pow,na]
  have ppos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have qpos : (0:ℤ)<q := by exact_mod_cast hq.pos
  have rpos : (0:ℤ)<r := by exact_mod_cast hr.pos
  have pl : (5:ℤ)≤p := by exact_mod_cast p5
  rcases sign_cases o.delta_sq with d|d
  · rw [d,Int.cast_one] at U V
    have ru : u^2*Q.f (star (a^2))=Q.f (a^2) := (ratio_pow Q.f hu 2).symm
    have rv : v^2*R.f (star (a^2))=R.f (a^2) := (ratio_pow R.f hv 2).symm
    have qn := height_fourth hq qo Q.f (z:=a^2)
      (by
        rw [normZ_pow,na]
        intro h
        exact (prime_not_dvd hq hp pq.symm) ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h)) axes4 ru
      (by rwa [←pow_mul] : (u^2)^4=1)
    have rn := height_fourth hr ro R.f (z:=a^2)
      (by
        rw [normZ_pow,na]
        intro h
        exact (prime_not_dvd hr hp pr.symm) ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow h)) axes4 rv
      (by rwa [←pow_mul] : (v^2)^4=1)
    rw [normZ_pow,na] at qn rn
    have qb := mul_le_mul qn rn (by positivity) (by positivity)
    have sq := mul_self_lt_mul_self (show (0:ℤ)≤(p:ℤ)^4 by positivity) balance
    have big : (p:ℤ)^4*(p:ℤ)^4 < (p:ℤ)^4*36 := by
      ring_nf at qb sq ⊢
      linarith only [qb,sq]
    have small := lt_of_mul_lt_mul_left big (by positivity : 0≤(p:ℤ)^4)
    have large : (5:ℤ)^4 ≤ (p:ℤ)^4 := by gcongr
    norm_num at large
    omega
  · rw [d,Int.cast_neg,Int.cast_one] at U V
    have du := real_dvd_of_neg hq qo Q.f (z:=a^8) (by rw [ratio_pow Q.f hu 8,U,neg_one_mul])
    have dv := real_dvd_of_neg hr ro R.f (z:=a^8) (by rw [ratio_pow R.f hv 8,V,neg_one_mul])
    have both := joint_dvd hq hr qr du dv
    have small := corner_height (q:=q*r) normA axes8
      (Or.inl (by simpa only [←pow_mul,Nat.reduceMul] using both))
    have small' : (q:ℤ)*(r:ℤ)≤(p:ℤ)^2 := by exact_mod_cast small
    have ub := (norm_units hp hq pq nb P.f).2
    have uc := (norm_units hp hr pr nc P.f).2
    obtain ⟨x,hx⟩ := unit_ratio ub
    obtain ⟨y,hy⟩ := unit_ratio uc
    have h4 := (sum_edge_zero o (at_p P .fourth o ho ub uc hx hy)).1
    rw [d,Int.cast_neg,Int.cast_one,neg_neg] at h4
    have axesBC : ((b*c)^2).re≠0 ∧ ((b*c)^2).im≠0 := by
      simpa using AuditStageOne.axes_of_factor hq Q 1 (by decide) uqc
    have large := height_fourth hp po P.f
      (z:=b*c) (by
        rw [normZ_mul,nb,nc]
        intro h
        exact Or.elim ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h)
          (prime_not_dvd hp hq pq) (prime_not_dvd hp hr pr))
      axesBC (u:=x*y) (by rw [star_mul,map_mul,map_mul,←hx,←hy]; ring) h4
    rw [normZ_mul,nb,nc] at large
    have big : (p:ℤ)^2*(p:ℤ)^2 ≤ (p:ℤ)^2*2 := by nlinarith only [small',large]
    have tooSmall := le_of_mul_le_mul_left big (by positivity : 0<(p:ℤ)^2)
    nlinarith only [tooSmall,mul_self_le_mul_self (show (0:ℤ)≤5 by decide) pl]

#print axioms eee_namedWord
#print axioms square_no_layout
#print axioms fourth_no_layout
end ThreePrimeResidual.MagicNumbers

