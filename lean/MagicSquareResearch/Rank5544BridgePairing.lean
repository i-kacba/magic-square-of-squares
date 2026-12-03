import MagicSquareResearch.Rank5544BridgeSymbols

/-! The two Cassels generators in both orders. -/
namespace MagicSquareRank5544

open MagicSquareCorner5544

def triple (reverse : Bool) : Fin 3 → ℤ := if reverse then classB else classA

def points (reverse : Bool) : Fin 3 → Fin 3 → ℤ :=
  if reverse then ![![6,-12769,-1085365],![-6,614125,614125],![-2,115989,1681]]
  else tangentPoints

def coeff (reverse : Bool) (i : Fin 3) : Fin 3 → ℤ :=
  ![roots (i+1)-roots (i+2),triple reverse (i+1),-triple reverse (i+2)]
def projection (t : ℤ) (z : Fin 3 → ℤ) (i : Fin 3) : Fin 3 → ℤ :=
  ![t,z (i+1),z (i+2)]

def tangent (reverse : Bool) (t : ℤ) (z : Fin 3 → ℤ) (i : Fin 3) :=
  polar (coeff reverse i) (points reverse i) (projection t z i)

def localProduct (reverse : Bool) (p : ℕ) (t : ℤ) (z : Fin 3 → ℤ) :=
  ∏ i : Fin 3, hilbertFormula p (tangent reverse t z i) (triple (!reverse) i)

theorem forward_tangent (t : ℤ) (z : Fin 3 → ℤ) (i : Fin 3) :
    tangent false t z i = tangents t z i := by
  fin_cases i <;> rfl

private theorem fixed_data : ∀ r i, quad (coeff r i) (points r i) = 0 ∧
    Nat.gcd ((points r i 0).natAbs)
      (Nat.gcd ((points r i 1).natAbs) ((points r i 2).natAbs)) = 1 ∧
    (∀ j, (coeff r i j).natAbs ∣ bad.prod ^ 16) ∧ (triple r i).natAbs ∣ bad.prod ^ 16 := by
  decide +kernel

private theorem unit_outside {p : ℕ} (hp : p.Prime) (hb : p ∉ bad) {v : ℤ}
    (dvd : v.natAbs ∣ bad.prod ^ 16) : (v:ZMod p) ≠ 0 := by
  intro zero
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp zero
  have hh : p ∣ v.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
  have div := hp.dvd_of_dvd_pow (hh.trans dvd)
  exact hb (mem_list_primes_of_dvd_prod hp.prime
    (fun q hq => ((by decide +kernel : ∀ q ∈ bad, Nat.Prime q) q hq).prime) div)

private theorem projected {r : Bool} {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations (triple r) (t^2) z) (i : Fin 3) :
    quad (coeff r i) (projection t z i) = 0 := by
  rcases (by decide +kernel : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · change (roots 1-roots 2)*t^2+triple r 1*z 1^2+(-triple r 2)*z 2^2=0
    linear_combination h.1
  · change (roots 2-roots 0)*t^2+triple r 2*z 2^2+(-triple r 0)*z 0^2=0
    linear_combination h.2.1
  · change (roots 0-roots 1)*t^2+triple r 0*z 0^2+(-triple r 1)*z 1^2=0
    linear_combination h.2.2

private theorem constants_eq {r : Bool} {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations (triple r) (t^2) z) (i j : Fin 3) :
    triple r i*z i^2 + roots i*t^2 = triple r j*z j^2 + roots j*t^2 := by
  obtain ⟨h0,h1,h2⟩ := h
  have cases3 : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide +kernel
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> linarith only [h0,h1,h2]

private theorem primitive_point {p : ℕ} (hp : p.Prime) (r : Bool) (i : Fin 3) :
    PrimitiveAt p (points r i) := by
  by_contra! h
  change ¬ (∃ j, (points r i j:ZMod p) ≠ 0) at h
  have dv (j : Fin 3) : p ∣ (points r i j).natAbs := by
    have z : (points r i j:ZMod p) = 0 := by by_contra ne; exact h ⟨j,ne⟩
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
  have div := Nat.dvd_gcd (dv 0) (Nat.dvd_gcd (dv 1) (dv 2))
  rw [(fixed_data r i).2.1] at div
  exact hp.not_dvd_one div

/-- Both pairing orders are unramified outside the eleven listed primes on
every primitive integral cover point with nonzero tangent values. -/
theorem good_prime_product {p : ℕ} (hp : p.Prime) (hb : p ∉ bad) (r : Bool)
    {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations (triple r) (t^2) z)
    (prim : (t:ZMod p) ≠ 0 ∨ PrimitiveAt p z) (nz : ∀ i, tangent r t z i ≠ 0) :
    localProduct r p t z = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have odd : p ≠ 2 := fun eq => hb (eq ▸ (by decide : 2 ∈ bad))
  have two : (2:ZMod p) ≠ 0 := by
    have hh := unit_outside hp hb (v:=2) (by decide +kernel)
    simpa using hh
  unfold localProduct
  apply Finset.prod_eq_one
  intro i _
  have primitive : PrimitiveAt p (projection t z i) := by
    by_cases ht : (t:ZMod p) ≠ 0
    · exact ⟨0,ht⟩
    · have tz := not_ne_iff.mp ht
      obtain ⟨j,hj⟩ := prim.resolve_left ht
      refine ⟨1,?_⟩
      change (z (i+1):ZMod p) ≠ 0
      intro ez
      have eq := congrArg (fun n : ℤ => (n:ZMod p)) (constants_eq h j (i+1))
      push_cast at eq
      rw [tz,ez] at eq
      have un := unit_outside hp hb (fixed_data r j).2.2.2
      simp [un,hj] at eq
  apply hilbert_even_unit odd _ (unit_outside hp hb (fixed_data (!r) i).2.2.2)
  exact conic_even two (fun j => unit_outside hp hb ((fixed_data r i).2.2.1 j))
    (fixed_data r i).1 (projected h i) (primitive_point hp r i) primitive (nz i)

def reverseRow (row : LocalRow) : ℤ := localProduct true row.p row.t (formsB row.x)
def reversePrecision (row : LocalRow) : Bool := (List.finRange 3).all fun i =>
  let L := tangent true row.t (formsB row.x) i
  (L != 0) && decide (vp row.p L + 3 ≤ row.precision)

theorem reverse_certificate :
    localB.all reversePrecision = true ∧
    localB.map reverseRow = [1,-1,1,1,-1,-1,1,-1,1,1,1] ∧ (localB.map reverseRow).prod = 1 := by
  decide +kernel

/-- At the real place two negative coefficients of A test the second and
third B-tangents. Their signs are opposite at every point away from zeros. -/
theorem reverse_real_sign {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations classB (t^2) z) (h1 : tangent true t z 1 ≠ 0)
    (h2 : tangent true t z 2 ≠ 0) : tangent true t z 1 * tangent true t z 2 < 0 := by
  let L := tangent true t z
  have polar_sign {a b c u v w x y j : ℤ} (bc : 0 < b*c)
      (P : a*u^2+b*v^2+c*w^2=0) (Q : a*x^2+b*y^2+c*j^2=0)
      (nz : a*u*x+b*v*y+c*w*j ≠ 0) :
      0 < (a*u*x+b*v*y+c*w*j)*(a*u*x) := by
    let l := a*u*x+b*v*y+c*w*j
    have eq : l*(l-2*a*u*x) = -(b*c)*(v*j-w*y)^2 := by
      dsimp [l]
      linear_combination (b*y^2+c*j^2)*P - a*u^2*Q
    have hn := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bc.le) (sq_nonneg (v*j-w*y))
    change l ≠ 0 at nz
    change 0 < l*(a*u*x)
    nlinarith only [eq,hn,sq_pos_of_ne_zero nz]
  have Q1 : (-9997)*z 0^2+58081025406250*t^2+4453*z 2^2 = 0 := by
    have hh := h.2.1
    change (58081025406250-0)*t^2+4453*z 2^2-9997*z 0^2=0 at hh
    linear_combination hh
  have Q2 : 9997*z 0^2+(-44516641)*z 1^2+(-2175183219209)*t^2 = 0 := by
    have hh := h.2.2
    change (0-2175183219209)*t^2+9997*z 0^2-44516641*z 1^2=0 at hh
    linear_combination hh
  have e1 : (-9997)*614125*z 0+58081025406250*(-6)*t+4453*614125*z 2 = L 1 := by
    change _ = (58081025406250-0)*(-6)*t+4453*614125*z 2+(-9997)*614125*z 0
    ring
  have e2 : 9997*115989*z 0+(-44516641)*1681*z 1+(-2175183219209)*(-2)*t = L 2 := by
    change _ = (0-2175183219209)*(-2)*t+9997*115989*z 0+(-44516641)*1681*z 1
    ring
  have s1 := polar_sign (u:=614125) (v:=-6) (w:=614125) (by decide)
    (by decide +kernel) Q1 (e1 ▸ h1)
  have s2 := polar_sign (u:=115989) (v:=1681) (w:=-2) (by decide)
    (by decide +kernel) Q2 (e2 ▸ h2)
  rw [e1] at s1
  rw [e2] at s2
  have ss1 : L 1*z 0 < 0 := by linarith only [s1]
  have ss2 : 0 < L 2*z 0 := by linarith only [s2]
  rcases mul_neg_iff.mp ss1 with ⟨hl, hz⟩ | ⟨hl,hz⟩
  · exact mul_neg_of_pos_of_neg hl ((mul_pos_iff.mp ss2).resolve_left (by rintro ⟨_,hn⟩; linarith)).1
  · exact mul_neg_of_neg_of_pos hl ((mul_pos_iff.mp ss2).resolve_right (by rintro ⟨_,hn⟩; linarith)).1

private theorem dependent_pair {c u v : Fin 3 → ℤ}
    (h : polar c u v = 0) (P : quad c u = 0) (Q : quad c v = 0)
    (hc : c 0*c 1 ≠ 0) : u 0*v 1 = u 1*v 0 := by
  let L := polar c u v
  have eq : L*(L-2*c 2*u 2*v 2) = -(c 0*c 1)*(u 0*v 1-u 1*v 0)^2 := by
    dsimp [L,polar]
    unfold quad at P Q
    linear_combination (c 0*v 0^2+c 1*v 1^2)*P - c 2*u 2^2*Q
  change L=0 at h
  rw [h,zero_mul] at eq
  have sq := (mul_eq_zero.mp eq.symm).resolve_left (neg_ne_zero.mpr hc)
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp sq)

/-- None of the six tangent hyperplanes contains a rational cover point on
the affine chart. Contact would force an explicitly nonsquare integer to
be a rational square. -/
theorem tangent_nonzero {r : Bool} {t : ℤ} {z : Fin 3 → ℤ}
    (ht : t ≠ 0) (h : coverEquations (triple r) (t^2) z) (i : Fin 3) : tangent r t z i ≠ 0 := by
  intro zero
  let j := i+1
  let a := points r i 0
  let b := points r i 1
  have eq : a*z j=b*t := dependent_pair zero (fixed_data r i).1 (projected h i)
    ((by decide +kernel : ∀ r i, coeff r i 0 * coeff r i 1 ≠ 0) r i)
  have he := constants_eq h i j
  let N := triple r i*(triple r j*b^2+(roots j-roots i)*a^2)
  have id : (triple r i*a*z i)^2 = N*t^2 := by
    dsimp [N]
    have eq2 := congrArg (fun n : ℤ => n^2) eq
    change (a*z j)^2=(b*t)^2 at eq2
    linear_combination triple r i*a^2*he + triple r i*triple r j*eq2
  have rat : IsSquare (N:ℚ) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨((triple r i*a*z i:ℤ):ℚ)/(t:ℚ),?_⟩
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 2 (by exact_mod_cast ht : (t:ℚ) ≠ 0))).mpr
    exact_mod_cast id.symm
  have check : ∀ r i, ¬IsSquare (triple r i*(triple r (i+1)*(points r i 1)^2 +
      (roots (i+1)-roots i)*(points r i 0)^2)) := by decide +kernel
  exact check r i (Rat.isSquare_intCast_iff.mp rat)

private def partnerUnit (r : Bool) (p : ℕ) (i : Fin 3) : Bool :=
  let k := triple (!r) i
  (p != 2) && (vp p k == 0) && ((unitPart p k % (p:ℤ)) ^ ((p-1)/2) % (p:ℤ) == 1)

/-- Places where all three partner coefficients are square units give
trivial factors independently of the cover point. -/
def squareUnitPlaces (r : Bool) := bad.filter fun p => (List.finRange 3).all (partnerUnit r p)

theorem square_unit_product {r : Bool} {p : ℕ} (hm : p ∈ squareUnitPlaces r)
    (t : ℤ) (z : Fin 3 → ℤ) : localProduct r p t z = 1 := by
  have hh := (List.mem_filter.mp hm).2
  unfold localProduct
  apply Finset.prod_eq_one
  intro i _
  have check := List.all_eq_true.mp hh i (List.mem_finRange i)
  simp [partnerUnit] at check
  obtain ⟨⟨hp,hv⟩,unit⟩ := check
  simp only [hilbertFormula,if_neg hp,hv,unit,if_true,pow_zero,one_pow,mul_zero,
    zero_mul,Nat.cast_zero,mul_one]
  rfl

theorem square_unit_places :
    squareUnitPlaces false = [7,11,17] ∧ squareUnitPlaces true = [7,113,769] := by decide +kernel

#print axioms square_unit_places
#print axioms square_unit_product
#print axioms tangent_nonzero
#print axioms good_prime_product
#print axioms reverse_certificate
#print axioms reverse_real_sign

end MagicSquareRank5544

