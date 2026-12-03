import MagicSquareResearch.ThreePrimeResidualEFC

/-! Independent physical exclusions for the two CFC forms I0:0000/0101/0*0{0,1}. -/
namespace ThreePrimeResidual.AuditAxes
open MagicSquareCenter

def weights (t : Bool) : Fin 3 → Fin 4 → ℤ :=
  ![![-1,-2,-2,-2], ![-1,1,-1,1], ![-1,0,-1,if t then 1 else -1]]

def column (t : Bool) (a b c : G) (j : Fin 4) :=
  factor a 2 (weights t 0 j) * factor b 1 (weights t 1 j) * factor c 1 (weights t 2 j)

private def w0 (a b c : G) := a*(star a)^3*(star b)^2*(star c)^2
private def w1 (a b c : G) := (star a)^4*b^2*(c*star c)
private def w2 (a b c : G) := (star a)^4*(star b)^2*(star c)^2
private def w3 (t : Bool) (a b c : G) := (star a)^4*b^2*(if t then c^2 else (star c)^2)

private theorem cols (t : Bool) (a b c : G) :
    column t a b c = ![w0 a b c,w1 a b c,w2 a b c,w3 t a b c] := by
  funext j
  fin_cases j <;> cases t
  · change (a^1 * (star a)^3) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = w0 a b c
    simp [w0]
  · change (a^1 * (star a)^3) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = w0 a b c
    simp [w0]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^1 * (star c)^1) = w1 a b c
    simp [w1]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^1 * (star c)^1) = w1 a b c
    simp [w1]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = w2 a b c
    simp [w2]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = w2 a b c
    simp [w2]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^0 * (star c)^2) = w3 false a b c
    simp [w3]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^2 * (star c)^0) = w3 true a b c
    simp [w3]

private def Fits (t : Bool) (a b c : G) :=
  Layout (offset (w0 a b c)) (offset (w1 a b c)) (offset (w2 a b c)) (offset (w3 t a b c))

private theorem corner_one_zero {R : Type*} [CommRing R] {a b c d : R}
    (h : Layout a b c d) (hb : b=0) : PM a c := by
  obtain ⟨u,v,hu,hv,hc,_⟩ := h
  unfold PM at *
  grind

macro "audit_expand" : tactic => `(tactic|
  simp only [diff,w0,w1,w2,w3,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,
    Nat.reduceMul,Bool.false_eq_true,if_false,if_true])

private theorem at_p {p : ℕ} {a b c : G} (t : Bool) (h : Fits t a b c)
    (P : Component p a) (ub : IsUnit (P.f b)) (uc : IsUnit (P.f c))
    (uC : IsUnit (P.f (star c))) : PM (P.f (c^2)) (P.f (star (c^2))) := by
  let f := P.f
  have n2 : f a^2=0 := P.kill
  have n6 : f a^6=0 := by rw [show 6=2*3 by decide,pow_mul,n2]; simp
  have n8 : f a^8=0 := by rw [show 8=2*4 by decide,pow_mul,n2]; simp
  have zero : diff f (w0 a b c)=0 := by audit_expand; simp [n2,n6]
  have H := (corner_zero (layout_diff h f) zero).2
  change PM (f _) (f _)
  rw [star_pow,map_pow,map_pow]
  cases t
  · let K := f (star a)^8 * f b^4 * f (star c)^2
    apply pm_cancel (((P.other.pow 8).mul (ub.pow 4)).mul (uC.pow 2) : IsUnit K)
    convert H using 1 <;> (try audit_expand) <;> simp only [n8,mul_zero,sub_zero] <;> ring
  · let K := f (star a)^8 * f b^4 * f c^2
    apply pm_cancel (((P.other.pow 8).mul (ub.pow 4)).mul (uc.pow 2) : IsUnit K)
    convert pm_symm H using 1 <;> (try audit_expand) <;> simp only [n8,mul_zero,sub_zero] <;> ring

private theorem at_r {r : ℕ} {a b c : G} (t : Bool) (h : Fits t a b c)
    (R : Component r c) (uA : IsUnit (R.f (star a))) (uB : IsUnit (R.f (star b))) :
    PM (R.f (a^2)) (R.f (star (a^2))) := by
  let f := R.f
  have n2 : f c^2=0 := R.kill
  have n4 : f c^4=0 := by rw [show 4=2*2 by decide,pow_mul,n2]; simp
  have zero : diff f (w1 a b c)=0 := by audit_expand; simp [n2]
  have H := corner_one_zero (layout_diff h f) zero
  change PM (f _) (f _)
  rw [star_pow,map_pow,map_pow]
  let K := f (star a)^6 * f (star b)^4 * f (star c)^4
  apply pm_cancel (((uA.pow 6).mul (uB.pow 4)).mul (R.other.pow 4) : IsUnit K)
  convert H using 1 <;> (try audit_expand) <;> simp only [n4] <;> ring

private theorem axis_le {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (so : s%2=1)
    {z g : G} (ng : normZ g=(t:ℤ)) (C : Component s z) (T : Component t g)
    (ax : PM (C.f (g^2)) (C.f (star (g^2)))) : s≤t := by
  let : NeZero t := ⟨ht.ne_zero⟩
  have zz : T.f (g^4)=0 := by rw [map_pow,show 4=2*2 by decide,pow_mul,T.kill]; simp
  have nz := coords_nonzero T.f zz (by simpa only [star_pow,map_pow] using T.other.pow 4) ht.one_lt
  have sq : PM (C.f (g^4)) (C.f (star (g^4))) := by
    simp only [map_pow,star_pow] at ax ⊢
    left
    rcases ax with h|h
    · linear_combination (C.f g^2 + C.f (star g)^2)*h
    · linear_combination (C.f g^2 - C.f (star g)^2)*h
  exact corner_height ng nz (diff_coords hs so C.f sq)

theorem excluded {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) : ¬ Fits t a b c := by
  intro h
  obtain ⟨P⟩ := component hp po na
  obtain ⟨R⟩ := component hr ro nc
  have ac := norm_units hp hr pr nc P.f
  have pc := at_p t h P (norm_units hp hq pq nb P.f).1 ac.1 ac.2
  have rc := at_r t h R (norm_units hr hp pr.symm na R.f).2 (norm_units hr hq qr.symm nb R.f).2
  exact pr (le_antisymm (axis_le hp hr po nc P R pc) (axis_le hr hp ro na R P rc))

/-- The arithmetic exclusions at stages 3 and 5 for these two CFC matrices
hold for all choices of prime sizes, Gaussian generators and signed layouts. -/
theorem cfc_no_layout {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) : let d := fun j => offset (column t a b c j)
                 ¬ Layout (d 0) (d 1) (d 2) (d 3) := by
  dsimp only
  rw [cols]
  exact excluded hp hq hr pq pr qr po ro na nb nc t

#print axioms cfc_no_layout
end ThreePrimeResidual.AuditAxes
