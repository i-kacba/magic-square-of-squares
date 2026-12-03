import MagicSquareResearch.EFERungeIntegral

/-! Congruences for opposite Laurent monomials at two odd Gaussian phases. -/
namespace ThreePrimeResidual.EFERunge

open EFEPhaseFibers

def Multiple (d : G) (n : ℕ) (z : K) := ∃ k : K, Away d k ∧ z=(n:K)*k

def NearOne (d : G) (z : K) := ∃ k : K, Away d k ∧ z=1+8*k

theorem away_int (d : G) (n : ℤ) : Away d (n:K) := by
  simpa using Away.integer d (n:G)

theorem Multiple.add {d : G} {n : ℕ} {u v : K}
    (hu : Multiple d n u) (hv : Multiple d n v) : Multiple d n (u+v) := by
  obtain ⟨k,K₁,rfl⟩ := hu
  obtain ⟨l,L,rfl⟩ := hv
  exact ⟨k+l,K₁.add L,by ring⟩

theorem Multiple.smulInt {d : G} {n : ℕ} {u : K} (hu : Multiple d n u) (b : ℤ) :
    Multiple d n ((b:K)*u) := by
  obtain ⟨k,H,rfl⟩ := hu
  exact ⟨b*k,(away_int d b).mul H,by ring⟩

theorem Multiple.extract {d b : G} {n : ℕ} (co : IsCoprime (n:G) d)
    (M : Multiple d n (emb b)) : (n:G) ∣ b := by
  obtain ⟨k,⟨j,u,U⟩,E⟩ := M
  apply (co.pow_right (n:=j)).dvd_of_dvd_mul_right
  refine ⟨u,IsFractionRing.injective G K ?_⟩
  rw [map_mul,E,mul_assoc,U,map_mul,map_natCast]

theorem NearOne.mul {d : G} {x y : K} (hx : NearOne d x) (hy : NearOne d y) :
    NearOne d (x*y) := by
  obtain ⟨u,U,rfl⟩ := hx
  obtain ⟨v,V,rfl⟩ := hy
  have E : Away d (8:K) := by exact_mod_cast away_int d 8
  exact ⟨u+v+8*u*v,(U.add V).add ((E.mul U).mul V),by ring⟩

theorem NearOne.pow {d : G} {x : K} (hx : NearOne d x) (n : ℕ) : NearOne d (x^n) := by
  induction n with
  | zero => exact ⟨0,by simpa using Away.integer d 0,by simp⟩
  | succ n ih => simpa only [pow_succ] using ih.mul hx

theorem near_zpow {d : G} {x : K} (hx : NearOne d x) (hi : NearOne d x⁻¹) (n : ℤ) :
    NearOne d (x^n) := by
  cases n with
  | ofNat n => simpa using hx.pow n
  | negSucc n => simpa [zpow_negSucc, inv_pow] using hi.pow (n+1)

theorem reciprocal_pair {d : G} {x y : K} (hx : NearOne d x) (hy : NearOne d y)
    (inv : x*y=1) : Multiple d 64 (x+y-2) ∧ Multiple d 16 (x-y) := by
  obtain ⟨u,U,rfl⟩ := hx
  obtain ⟨v,V,rfl⟩ := hy
  have neg : Away d (-1:K) := by exact_mod_cast away_int d (-1)
  have four : Away d (4:K) := by exact_mod_cast away_int d 4
  constructor
  · refine ⟨-1*u*v,(neg.mul U).mul V,?_⟩
    linear_combination inv
  · refine ⟨u+4*u*v,U.add ((four.mul U).mul V),?_⟩
    linear_combination -inv

private theorem eight_diff {a : G} (odd : Odd (normZ a)) :
    ∃ b : G, a^2-(star a)^2=(8:G)*b := by
  have prod : Even (a.re*a.im) := by
    by_cases hr : Even a.re
    · exact hr.mul_right _
    by_cases hi : Even a.im
    · exact hi.mul_left _
    have hr' := Int.not_even_iff_odd.mp hr
    have hi' := Int.not_even_iff_odd.mp hi
    exact (Int.not_odd_iff_even.mpr ((hr'.pow (n:=2)).add_odd (hi'.pow (n:=2))) odd).elim
  obtain ⟨b,B⟩ := prod
  refine ⟨⟨0,b⟩,?_⟩
  ext <;> simp [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> nlinarith [B]

theorem near_phase {d a : G} (ha : a≠0) (odd : Odd (normZ a))
    (ad : (star a)^2 ∣ d) : NearOne d (phase a) := by
  obtain ⟨b,B⟩ := eight_diff odd
  have N : emb ((star a)^2)≠0 := emb_ne (pow_ne_zero _ (by simpa using ha))
  refine ⟨emb b/emb ((star a)^2),Away.fraction (pow_ne_zero _ (by simpa using ha)) ad b,?_⟩
  have C := congrArg emb B
  simp only [map_sub,map_mul,map_ofNat] at C
  unfold phase
  field_simp [N]
  linear_combination C

def commonOddDen (p r : ℕ) : G := ((p:G)*r)^2

theorem near_of_odd_norms {a c : G} {p r : ℕ} (an : a≠0) (cn : c≠0)
    (po : p%2=1) (ro : r%2=1) (na : normZ a=p) (nc : normZ c=r) :
    let d := commonOddDen p r
    NearOne d (phase a) ∧ NearOne d (phase a)⁻¹ ∧ NearOne d (phase c) ∧ NearOne d (phase c)⁻¹ := by
  have pair {z : G} {n : ℕ} (hn : z≠0) (no : n%2=1) (nz : normZ z=n)
      (nd : (n:G) ∣ (p:G)*r) : NearOne (commonOddDen p r) (phase z) ∧
        NearOne (commonOddDen p r) (phase z)⁻¹ := by
    have odd : Odd (normZ z) := by rw [nz,Int.odd_iff]; exact_mod_cast no
    have h : (n:G) = z*star z := by rw [←Int.cast_natCast,←nz,normZ_eq,Zsqrtd.norm_eq_mul_conj]
    rw [h] at nd
    have dz := pow_dvd_pow_of_dvd ((dvd_mul_right z (star z)).trans nd) 2
    have ds := pow_dvd_pow_of_dvd ((dvd_mul_left (star z) z).trans nd) 2
    have A := hn
    refine ⟨near_phase A odd ds,?_⟩
    have B := near_phase (a:=star z) (by simpa using A) (by simpa only [normZ_star] using odd)
      (d:=commonOddDen p r) (by simpa only [star_star,commonOddDen] using dz)
    simpa [phase, inv_div] using B
  obtain ⟨A,B⟩ := pair an po na (dvd_mul_right ..)
  obtain ⟨C,D⟩ := pair cn ro nc (dvd_mul_left ..)
  exact ⟨A,B,C,D⟩

theorem physical_near {a c : G} {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (po : p%2=1) (ro : r%2=1) (na : normZ a=p) (nc : normZ c=r) :
    let d := commonOddDen p r
    NearOne d (phase a) ∧ NearOne d (phase a)⁻¹ ∧ NearOne d (phase c) ∧ NearOne d (phase c)⁻¹ :=
  near_of_odd_norms (generator_ne hp na) (generator_ne hr nc) po ro na nc

theorem coprime_dyadic (p r n : ℕ) (po : p%2=1) (ro : r%2=1) :
    IsCoprime ((2:G)^n) (commonOddDen p r) := by
  have one (k : ℕ) (ko : k%2=1) : IsCoprime (2:G) (k:G) := by
    have C : IsCoprime (2:ℤ) (k:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by
      simpa using Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ko))
    simpa using C.map (Int.castRingHom G)
  exact ((one p po).mul_right (one r ro)).pow

#print axioms reciprocal_pair
#print axioms physical_near
#print axioms coprime_dyadic
end ThreePrimeResidual.EFERunge
