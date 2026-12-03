import MagicSquareResearch.ThreePrimeResidualAuditReduction
import MagicSquareResearch.EFEExceptionalBounds

/-! Prime lower bounds for every row of the p²qr monomial ledger. -/
namespace ThreePrimeResidual.AuditFloors
open Audit AuditCone

private theorem residue_bound {s : ℕ} (hs : s.Prime) (split : s%4=1)
    {x : ZMod (s^2)} (h : PM (x^4) 2) : 73≤ s := by
  by_contra! H
  have list : ∀ n : Fin 73, n.val.Prime → n.val%4=1 →
      n.val=5 ∨ n.val=13 ∨ n.val=17 ∨ n.val=29 ∨ n.val=37 ∨ n.val=41 ∨ n.val=53 ∨ n.val=61 := by
    decide +kernel
  let f := ZMod.castHom (dvd_pow_self s (by decide : 2≠0)) (ZMod s)
  have reduced : (f x)^4=(2:ZMod s) ∨ (f x)^4= -2 := by
    rcases h with h|h
    · left; simpa only [map_pow,map_ofNat,map_neg] using congrArg f h
    · right; simpa only [map_pow,map_ofNat,map_neg] using congrArg f h
  have contra : ∀ u : ZMod s, u^4≠2 ∧ u^4≠ -2 := by
    rcases list ⟨s,H⟩ hs split with e|e|e|e|e|e|e|e <;> change s=_ at e <;> subst s <;> decide +kernel
  exact reduced.elim (contra _).1 (contra _).2

private theorem fourth_ratio {s : ℕ} (hs : s.Prime) (split : s%4=1)
    {a b : ZMod (s^2)} (ub : IsUnit b) (h : PM (a^4) (2*b^4)) : 73≤ s := by
  obtain ⟨x,xe⟩ := EFEExceptional.unit_ratio (a:=a) ub
  apply residue_bound hs split (x:=x)
  apply pm_cancel (ub.pow 4)
  simpa only [←xe,mul_pow] using h

private abbrev name := "I2:0000/*001/01*0"
private def w3 (a b c : G) := (star a)^4*b^2*(star c)^2
private def Fits (a b c : G) :=
  Layout (offset (c0 a b c)) (offset (c1 a b c)) (offset (e2 false a b c)) (offset (w3 a b c))
theorem columns_2155 (a b c : G) :
    namedWord name a b c = ![c0 a b c,c1 a b c,e2 false a b c,w3 a b c] := by
  funext j
  fin_cases j
  · change (a^0*(star a)^4)*(b^1*(star b)^1)*(c^0*(star c)^2) = c0 a b c
    simp [c0]
  · change (a^0*(star a)^4)*(b^0*(star b)^2)*(c^2*(star c)^0) = c1 a b c
    simp [c1]
  · change (a^1*(star a)^3)*(b^0*(star b)^2)*(c^1*(star c)^1) = e2 false a b c
    simp [e2]
  · change (a^0*(star a)^4)*(b^2*(star b)^0)*(c^0*(star c)^2) = w3 a b c
    simp [w3]

private theorem double_corner {R : Type*} [CommRing R] {a b c d : R} (h : Layout a b c d)
    (z : c=0) : PM d (2*b) := by
  obtain ⟨u,v,_,vsign,cz,dv⟩ := h
  subst c
  unfold PM at *
  grind

macro "expand_floor" : tactic => `(tactic|
  simp only [diff,c0,c1,e2,w3,Bool.false_eq_true,if_false,star_mul,star_pow,star_star,
    map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul])

theorem exceptional_floors {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%4=1) (ro : r%4=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (h : let d := fun j => offset (namedWord name a b c j)
         Layout (d 0) (d 1) (d 2) (d 3)) : 73≤p ∧ 73≤r := by
  dsimp only at h
  rw [columns_2155] at h
  have phys : Fits a b c := h
  obtain ⟨P⟩ := component hp (by omega) na
  obtain ⟨R⟩ := component hr (by omega) nc
  have ap6 : P.f a^6=0 := by rw [show 6=2*3 by decide,pow_mul,P.kill]; simp
  have ap8 : P.f a^8=0 := by rw [show 8=2*4 by decide,pow_mul,P.kill]; simp
  have cr4 : R.f c^4=0 := by rw [show 4=2*2 by decide,pow_mul,R.kill]; simp
  have pz : diff P.f (e2 false a b c)=0 := by expand_floor; simp [P.kill,ap6]
  have rz : diff R.f (e2 false a b c)=0 := by expand_floor; simp [R.kill]
  have Hp := double_corner (layout_diff phys P.f) pz
  have Hr := double_corner (layout_diff phys R.f) rz
  constructor
  · apply fourth_ratio hp po (a:=P.f b*P.f (star c)) ((norm_units hp hq pq nb P.f).2.mul (norm_units hp hr pr nc P.f).1)
    apply pm_cancel (P.other.pow 8)
    convert Hp using 1 <;> expand_floor <;> simp only [ap8,mul_zero,sub_zero] <;> ring
  · apply fourth_ratio hr ro (a:=(R.f (star a))^2) ((norm_units hr hp pr.symm na R.f).1.pow 2)
    apply pm_cancel (((norm_units hr hq qr.symm nb R.f).1.pow 4).mul (R.other.pow 4))
    have hr' : PM (diff R.f (w3 a b c)) (-(2*diff R.f (c1 a b c))) := by
      unfold PM at Hr ⊢
      grind
    convert hr' using 1 <;> expand_floor <;> simp only [cr4,mul_zero,zero_mul,sub_zero,zero_sub] <;> ring

private theorem floor_rows : ledger.all (fun c => decide (if c.key=2155 then
    c.floors=![17,5,73] else c.floors=![5,5,5])) = true := by decide +kernel
private theorem special_name : catalogue.all (fun e => decide (e.1=2155 → e.2=name)) = true := by decide +kernel

/-- All lower bounds in the 117 numerical certificates follow from the physical layout. -/
theorem ledger_floors {k : ℕ} {label : String} (listed : (k,label)∈catalogue)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%4=1) (qo : q%4=1) (ro : r%4=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (physical : let d := fun j => offset (namedWord label a b c j)
                Layout (d 0) (d 1) (d 2) (d 3))
    {t : Certificate} (member : t∈ledger) (eqk : t.key=k) :
    ∀ i, t.floors i ≤ (![ (p:ℚ),(q:ℚ),(r:ℚ)] : Fin 3 → ℚ) i := by
  have floors := of_decide_eq_true (List.all_eq_true.mp floor_rows t member)
  have five (s : ℕ) (hs : s.Prime) (mod4 : s%4=1) : 5≤ s := by have := hs.two_le; omega
  by_cases special : k=2155
  · have eqn := of_decide_eq_true (List.all_eq_true.mp special_name (k,label) listed)
    have lab : label=name := eqn special
    rw [lab] at physical
    obtain ⟨P,R⟩ := exceptional_floors hp hq hr pq pr qr po ro na nb nc physical
    rw [if_pos (eqk.trans special)] at floors
    rw [floors]
    intro i
    fin_cases i <;> norm_num <;> first | exact_mod_cast (show 17≤p by omega) | exact_mod_cast five q hq qo | exact_mod_cast R
  · rw [if_neg (fun w => special (eqk.symm.trans w))] at floors
    rw [floors]
    intro i
    fin_cases i <;> norm_num <;> first | exact_mod_cast five p hp po | exact_mod_cast five q hq qo | exact_mod_cast five r hr ro

#print axioms exceptional_floors
#print axioms ledger_floors
end ThreePrimeResidual.AuditFloors
