import MagicSquareResearch.ThreePrimeResidualAuditStageOneNamedCorner

/-! The seven stage-one ECC rows combine one edge height and two corner heights. -/
namespace ThreePrimeResidual.AuditStageOne

open Audit

def stageOneECC : List (ℕ × String) := [
  (2147,"I2:0000/*001/*010"),
  (2149,"I2:0000/*001/*011"),
  (2165,"I2:0000/*001/0*10"),
  (2167,"I2:0000/*001/0*11"),
  (2313,"I2:0000/*010/*011"),
  (2331,"I2:0000/*010/0*11"),
  (2413,"I2:0000/*011/0*11")]

private def cornerRow (name : String) (i : Fin 3) : Prop :=
  (namedWeights name i 0 = 0 ∧ namedWeights name i 1 = -1) ∨
  (namedWeights name i 0 = -1 ∧ namedWeights name i 1 = 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem ecc_incidence {k : ℕ} {name : String} (row : (k,name) ∈ stageOneECC) :
    namedWeights name 0 0 = -2 ∧ namedWeights name 0 1 = -2 ∧ namedWeights name 0 2 = -1 ∧
    cornerRow name 1 ∧ cornerRow name 2 ∧
    (∀ i : Fin 3, i≠0 → ∀ j : Fin 4,
      j≠(if namedWeights name i 0=0 then (0:Fin 4) else 1) →
      namedWeights name i j= -(block i:ℤ) ∨ namedWeights name i j=block i) := by
  simp only [stageOneECC,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold cornerRow <;> decide +kernel

private theorem factor_pair (b : G) {x y : ℤ}
    (h : (x=0 ∧ y= -1) ∨ (x= -1 ∧ y=0)) :
    let z := if x=0 then b else star b
    factor b 1 x = star b*z ∧ factor b 1 y = star b*star z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;> norm_num [factor,Int.toNat] <;> ring

private theorem no_dvd_other {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (ne : s≠t) :
    ¬ (s:ℤ) ∣ (t:ℤ) := by
  intro hd
  exact ne ((Nat.prime_dvd_prime_iff_eq hs ht).mp (by exact_mod_cast hd))

private theorem ecc_edge {k : ℕ} {name : String} (row : (k,name) ∈ stageOneECC)
    {p q r : ℕ} {a b c : G} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1)
    (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (h : Layout (offset (namedWord name a b c 0)) (offset (namedWord name a b c 1))
      (offset (namedWord name a b c 2)) (offset (namedWord name a b c 3))) :
    (p:ℤ)^4 < 2*(q:ℤ)*(r:ℤ) := by
  obtain ⟨h0,h1,h2,hb,hc,_⟩ := ecc_incidence row
  obtain ⟨P⟩ := component hp po na
  let B := if namedWeights name 1 0=0 then b else star b
  let C := if namedWeights name 2 0=0 then c else star c
  let A := (star a)^4*star b*star c
  let X := B*C
  have nb' : normZ B=(q:ℤ) := by dsimp [B]; split <;> simp [normZ_star,nb]
  have nc' : normZ C=(r:ℤ) := by dsimp [C]; split <;> simp [normZ_star,nc]
  have N : normZ X=(q:ℤ)*(r:ℤ) := by rw [show X=B*C from rfl,normZ_mul,nb',nc']
  have hb' : factor b 1 (namedWeights name 1 0)=star b*B ∧
      factor b 1 (namedWeights name 1 1)=star b*star B := factor_pair b hb
  have hc' : factor c 1 (namedWeights name 2 0)=star c*C ∧
      factor c 1 (namedWeights name 2 1)=star c*star C := factor_pair c hc
  have c0 : namedWord name a b c 0=A*X := by
    unfold namedWord
    rw [hb'.1,hc'.1,h0]
    norm_num [A,X,factor,Int.toNat]
    ring
  have c1 : namedWord name a b c 1=A*star X := by
    unfold namedWord
    rw [hb'.2,hc'.2,h1]
    norm_num [A,X,factor,Int.toNat,star_mul]
    ring
  have K (m : ℕ) (hm : 0 < m) : (P.f a^m)^2=0 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,P.kill,zero_pow hm.ne']
  have e : diff P.f (namedWord name a b c 2)=0 := by
    unfold namedWord
    rw [h2]
    norm_num [factor,Int.toNat,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
      P.kill,K 3 (by decide)]
  have kill : P.f (star A)^2=0 := by
    simp [A,star_mul,star_pow,map_mul,map_pow,mul_pow,K 4 (by decide)]
  have unit : IsUnit (P.f A) := by
    simpa [A] using ((P.other.pow 4).mul (norm_units hp hq pq nb P.f).2).mul
      (norm_units hp hr pr nc P.f).2
  obtain ⟨Q⟩ := component hq qo nb'
  have axes : (X^2).re≠0 ∧ (X^2).im≠0 := by
    simpa [X] using axes_of_factor hq Q 1 (by decide) (norm_units hq hr qr nc' Q.f).2
  have free : ¬(p:ℤ) ∣ normZ X := by
    rw [N]
    intro hd
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).elim
      (no_dvd_other hp hq pq) (no_dvd_other hp hr pr)
  have bound := edge_bound hp po P.f h (Or.inl c0) (Or.inl c1) (Or.inl e) kill unit free axes
  rw [N] at bound
  nlinarith only [bound]

private theorem corner_row_height {i : Fin 3} (ib : block i = 1) {name : String}
    (cr : cornerRow name i)
    (extreme : ∀ j : Fin 4, j≠(if namedWeights name i 0=0 then (0:Fin 4) else 1) →
      namedWeights name i j= -(block i:ℤ) ∨ namedWeights name i j=block i) :
    let exc : Bool := !decide (namedWeights name i 0=0)
    (-(block i:ℤ) < namedWeights name i (if exc then 1 else 0) ∧
      namedWeights name i (if exc then 1 else 0) < block i) ∧
    (∀ j : Fin 4, j≠(if exc then 1 else 0) →
      namedWeights name i j= -(block i:ℤ) ∨ namedWeights name i j=block i) := by
  rcases cr with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · simpa [h0,ib] using extreme
  · simpa [h0,h1,ib] using extreme

theorem ecc_no_layout {k : ℕ} {name : String} (row : (k,name) ∈ stageOneECC)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ)) :
    let w := fun j => namedWord name a b c j
    ¬ Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)) := by
  dsimp only
  intro h
  have ep := ecc_edge row hp hq hr pq pr qr po qo na nb nc h
  obtain ⟨_,_,_,cq,cr,rest⟩ := ecc_incidence row
  have bound (i : Fin 3) (ib : block i=1) (ni : i≠0) (cRow : cornerRow name i) :=
    let ex := !decide (namedWeights name i 0=0)
    let facts := corner_row_height ib cRow (rest i ni)
    named_corner_height name i ex hp hq hr pq pr qr po qo ro na nb nc facts.1 facts.2
      (named_offset_ne_zero name _ hp hq hr pq pr qr po na nb nc) h
  have uq : (q:ℤ)^12 < 4*((p:ℤ)^4*(r:ℤ)^2)^2 := bound 1 (by decide) (by decide) cq
  have ur : (r:ℤ)^12 < 4*((p:ℤ)^4*(q:ℤ)^2)^2 := bound 2 (by decide) (by decide) cr
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have qp : (0:ℤ)<q := by exact_mod_cast hq.pos
  have rp : (0:ℤ)<r := by exact_mod_cast hr.pos
  have N := mul_lt_mul'' uq ur (by positivity) (by positivity)
  have Nh : ((q:ℤ)^4*(r:ℤ)^4)*((q:ℤ)^8*(r:ℤ)^8)
      < ((q:ℤ)^4*(r:ℤ)^4)*(16*(p:ℤ)^16) := by
    calc
      _ = (q:ℤ)^12*(r:ℤ)^12 := by ring
      _ < (4*((p:ℤ)^4*(r:ℤ)^2)^2)*(4*((p:ℤ)^4*(q:ℤ)^2)^2) := N
      _ = _ := by ring
  have outer := lt_of_mul_lt_mul_left Nh (by positivity)
  have two := mul_self_lt_mul_self (show (0:ℤ)≤(p:ℤ)^4 by positivity) ep
  have thr := mul_self_lt_mul_self (show (0:ℤ)≤((p:ℤ)^4)*((p:ℤ)^4) by positivity) two
  have outer' : (p:ℤ)^16 < 16*(q:ℤ)^4*(r:ℤ)^4 := by nlinarith only [thr]
  have product : ((q:ℤ)^4*(r:ℤ)^4)*((q:ℤ)^4*(r:ℤ)^4)
      < ((q:ℤ)^4*(r:ℤ)^4)*256 := by
    nlinarith only [outer,mul_lt_mul_of_pos_left outer' (by decide : (0:ℤ)<16)]
  have cap := lt_of_mul_lt_mul_left product (by positivity)
  have q2 : (2:ℤ)≤q := by exact_mod_cast hq.two_le
  have r2 : (2:ℤ)≤r := by exact_mod_cast hr.two_le
  have big : (2:ℤ)^4*(2:ℤ)^4≤(q:ℤ)^4*(r:ℤ)^4 := by gcongr
  norm_num at big
  omega

#print axioms ecc_no_layout
end ThreePrimeResidual.AuditStageOne
