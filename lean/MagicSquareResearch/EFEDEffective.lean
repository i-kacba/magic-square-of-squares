import MagicSquareResearch.EFEPhaseBoundary
import MagicSquareResearch.EFEExceptionalJoint

/-! A rational quotient for the D EFE determinant. -/
namespace ThreePrimeResidual.EFEDEffective
open FullPrime EFEFullPrime EFEPhaseFibers

def projected {R : Type*} [CommRing R] (s t v w u : R) : R :=
  -v*(w^3+s*w)*u^4 + t*(v*w^3+w^2-s)*u^3 +
    2*s*(1-w^4)*u^2 + t*(s*w^4-w^2-v*w)*u + v*(w+s*w^3)

theorem projection_identity {R : Type*} [CommRing R] (s t v : Bool) (x y : R) :
    projected (signed s 1) (signed t 1) (signed v 1) (x^2) (x*y) =
      x^2 * EFEPhaseTorus.equation .D x y s t v := by
  rw [show Pattern.D = (if true then .D else .B) by rfl, EFEPhaseBoundary.branch_model]
  unfold projected EFEBDBranch.clearedDet
  simp only [if_true]
  ring

theorem projected_of_det {a c : G} (ha : a ≠ 0) (hc : c ≠ 0) (s t v : Bool)
    (h : EFECoordinate.determinant .D a c s t v = 0) :
    projected (signed s 1) (signed t 1) (signed v 1) (phase a ^ 2) (phase a * phase c) = 0 := by
  rw [projection_identity s t v, EFEPhaseTorus.equation_of_det .D ha hc s t v h, mul_zero]

/-- Homogenization of D with signs (-,+,+). -/
def projectedHom {R : Type*} [CommRing R] (W V U N : R) : R :=
  (-W^3*V+W*V^3)*U^4 + (W^3*V+W^2*V^2+V^4)*U^3*N +
    2*(W^4-V^4)*U^2*N^2 + (-W^4-W^2*V^2-W*V^3)*U*N^3 +
    (W*V^3-W^3*V)*N^4

theorem projected_dehom {K : Type*} [Field K] (W V U N : K) (hV : V ≠ 0) (hN : N ≠ 0) :
    projectedHom W V U N = V^4*N^4*projected (-1) 1 1 (W/V) (U/N) := by
  unfold projectedHom projected
  field_simp
  ring

def cayley {R : Type*} [CommRing R] (m n : R) : R :=
  m^4*n^3+m^4*n-9*m^3*n^4+4*m^3*n^2-3*m^3-4*m^2*n^3-
    4*m^2*n+3*m*n^4+20*m*n^2+m+3*n^3+3*n

theorem cayley_identity {R : Type*} [CommRing R] (J m n : R) (h : J^2 = -1) :
    projectedHom (1+J*m) (1-J*m) (1+J*n) (1-J*n) = 4*J*cayley m n := by
  have h3 : J^3 = -J := by rw [pow_succ,h]; ring
  have h4 : J^4 = 1 := by rw [pow_succ,h3,neg_mul,← pow_two,h]; ring
  have h5 : J^5 = J := by rw [pow_succ,h4,one_mul]
  have h7 : J^7 = -J := by rw [show 7=4+3 by decide,pow_add,h4,h3,one_mul]
  unfold projectedHom cayley
  ring_nf
  simp only [h3,h5,h7]
  ring

def quotient {R : Type*} [CommRing R] (k l : R) : R :=
  k*(1-9*k)*l^3+(3*k^3-4*k^2+4*k+1)*l^2+
    (3*k^3+20*k^2-4*k-3)*l+3*k^2+k

theorem quotient_identity {K : Type*} [Field K] (m n : K) (hm : m ≠ 0) :
    m^2 * quotient (n/m) (m*n) = n * cayley m n := by
  unfold quotient cayley
  field_simp
  ring

theorem quotient_of_cayley {K : Type*} [Field K] {m n : K} (hm : m ≠ 0)
    (h : cayley m n = 0) : quotient (n/m) (m*n) = 0 := by
  have hh := quotient_identity m n hm
  rw [h, mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hm)

theorem quotient_lift {k l : ℚ} (hk : k ≠ 0) (hl : l ≠ 0) (h : quotient k l = 0) :
    (∃ m n : ℚ, m ≠ 0 ∧ n ≠ 0 ∧ n/m=k ∧ m*n=l ∧ cayley m n=0) ↔
      ∃ m : ℚ, m^2=l/k := by
  constructor
  · rintro ⟨m,n,hm,_,rfl,rfl,_⟩
    exact ⟨m, (eq_div_iff hk).mpr (by field_simp)⟩
  · rintro ⟨m,hm⟩
    have hh := (eq_div_iff hk).mp hm
    have nm : m ≠ 0 := by
      rintro rfl
      exact hl (by simpa using hh.symm)
    have e₁ : k*m/m=k := mul_div_cancel_right₀ _ nm
    have e₂ : m*(k*m)=l := by linear_combination hh
    have eq := quotient_identity m (k*m) nm
    rw [e₁,e₂,h,mul_zero] at eq
    exact ⟨m,k*m,nm,mul_ne_zero hk nm,e₁,e₂,
      (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero hk nm)⟩

def slope (z : G) : ℚ := z.im / z.re
private def I : G := ⟨0,1⟩

private theorem cast_phase (z : G) (hr : z.re ≠ 0) (hz : z ≠ 0) :
    let j := emb I
    let m : K := (slope z : K)
    1-j*m ≠ 0 ∧ emb z / emb (star z) = (1+j*m)/(1-j*m) := by
  dsimp only
  have hz' : emb (star z) ≠ 0 := emb_ne (by simpa using hz)
  have hr' : (z.re : K) ≠ 0 := by exact_mod_cast hr
  have repr : z = (z.re : G) + I*(z.im : G) := by
    ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul]
  have rev : star z = (z.re : G) - I*(z.im : G) := by
    ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_sub,Zsqrtd.im_sub]
  have plus : emb z = (z.re : K)*(1+emb I*(slope z : K)) := by
    conv_lhs => rw [repr]
    simp only [map_add,map_mul,map_intCast]
    unfold slope
    push_cast
    field_simp
  have minus : emb (star z) = (z.re : K)*(1-emb I*(slope z : K)) := by
    conv_lhs => rw [rev]
    simp only [map_sub,map_mul,map_intCast]
    unfold slope
    push_cast
    field_simp
  have nd : 1-emb I*(slope z : K) ≠ 0 := by
    intro he
    exact hz' (by rw [minus,he,mul_zero])
  exact ⟨nd, (div_eq_div_iff hz' nd).mpr (by rw [plus,minus]; ring)⟩

theorem cayley_of_det {a c : G} (ha : a ≠ 0) (hc : c ≠ 0)
    (hA : (a^4).re ≠ 0) (hC : ((a*c)^2).re ≠ 0)
    (h : EFECoordinate.determinant .D a c true false false = 0) :
    cayley (slope (a^4)) (slope ((a*c)^2)) = 0 := by
  obtain ⟨hm,hx⟩ := cast_phase (a^4) hA (pow_ne_zero _ ha)
  obtain ⟨hn,hy⟩ := cast_phase ((a*c)^2) hC (pow_ne_zero _ (mul_ne_zero ha hc))
  have hx' : phase a ^ 2 = emb (a^4) / emb (star (a^4)) := by
    simp [phase,div_pow,map_pow,star_pow,←pow_mul]
  have hy' : phase a * phase c = emb ((a*c)^2) / emb (star ((a*c)^2)) := by
    simp [phase,star_pow,star_mul,map_pow,map_mul,div_mul_div_comm,mul_pow,mul_comm]
  have he := projected_of_det ha hc true false false h
  simp only [signed,if_true,Bool.false_eq_true,if_false] at he
  rw [hx',hy',hx,hy] at he
  have hi : (emb I)^2 = -1 := by
    rw [← map_pow,show I^2 = -1 by decide,map_neg,map_one]
  have eq := projected_dehom (1+emb I*(slope (a^4) : K)) _
    (1+emb I*(slope ((a*c)^2) : K)) _ hm hn
  rw [he,mul_zero,cayley_identity _ _ _ hi] at eq
  have e := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num)
    (emb_ne (by decide : I ≠ 0)))
  have hcast (m n : ℚ) : ((cayley m n : ℚ) : K) = cayley (m : K) (n : K) := by
    unfold cayley
    push_cast <;> rfl
  have ez := (hcast _ _).trans e
  exact Rat.cast_eq_zero.mp ez

/-- Both rational coordinates here are extracted from the actual Gaussian phases. -/
theorem d_quotient_of_prime_det {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (po : p % 2 = 1)
    (pr : p ≠ r) {a c : G} (na : normZ a = p) (nc : normZ c = r)
    (h : EFECoordinate.determinant .D a c true false false = 0) :
    ∃ m n : ℚ, m = slope (a^4) ∧ n = slope ((a*c)^2) ∧
      m ≠ 0 ∧ n ≠ 0 ∧ quotient (n/m) (m*n)=0 := by
  obtain ⟨A⟩ := component hp po na
  let : NeZero p := ⟨hp.ne_zero⟩
  have az : A.f (a^4) = 0 := by
    rw [map_pow,show 4=2*2 by decide,pow_mul,A.kill]
    simp
  have au : IsUnit (A.f (star (a^4))) := by simpa only [star_pow,map_pow] using A.other.pow 4
  have ca := coords_nonzero A.f az au hp.one_lt
  have cc := EFESaturatedAxes.coords_ne hp hr pr po na nc
  have sa : slope (a^4) ≠ 0 := div_ne_zero (by exact_mod_cast ca.2) (by exact_mod_cast ca.1)
  have sc : slope ((a*c)^2) ≠ 0 := div_ne_zero (by exact_mod_cast cc.2) (by exact_mod_cast cc.1)
  exact ⟨_,_,rfl,rfl,sa,sc,quotient_of_cayley sa
    (cayley_of_det (generator_ne hp na) (generator_ne hr nc) ca.1 cc.1 h)⟩

#print axioms projection_identity
#print axioms quotient_lift
#print axioms d_quotient_of_prime_det
end ThreePrimeResidual.EFEDEffective
