import MagicSquareResearch.ThreePrimeResidualAuditStageOneCornerLayout

/-! Specialize the aligned projection identities to Schwarz's named columns. -/
namespace ThreePrimeResidual.AuditStageOne

open Audit

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def block (i : Fin 3) : ℕ := if i=0 then 2 else 1

private def atRow (a b c : G) (i : Fin 3) : G := if i=0 then a else if i=1 then b else c

private def complementary (name : String) (a b c : G) (i : Fin 3) (j : Fin 4) : G :=
  if i=0 then factor b 1 (namedWeights name 1 j) * factor c 1 (namedWeights name 2 j)
  else if i=1 then factor a 2 (namedWeights name 0 j) * factor c 1 (namedWeights name 2 j)
  else factor a 2 (namedWeights name 0 j) * factor b 1 (namedWeights name 1 j)

private theorem decomposition (name : String) (a b c : G) (i : Fin 3) (j : Fin 4) :
    namedWord name a b c j =
      factor (atRow a b c i) (block i) (namedWeights name i j) *
        complementary name a b c i j := by
  have e : (⟨2,by decide⟩:Fin 3) = 2 := by decide
  fin_cases i <;> norm_num [namedWord,atRow,block,complementary]
  all_goals try simp only [e]
  all_goals ring

private theorem index_range (name : String) (i : Fin 3) (j : Fin 4) :
    -(block i : ℤ) ≤ namedWeights name i j ∧ namedWeights name i j ≤ block i := by
  unfold namedWeights
  split
  · rename_i hi
    subst i
    norm_num [block]
    split <;> split <;> norm_num
  · rename_i hi
    rw [show block i=1 by simp [block,hi]]
    split <;> dsimp only <;> split <;> norm_num

private theorem norm_factor (z : G) (k : ℕ) {j : ℤ} (lo : -(k:ℤ)≤j) (hi : j≤k) :
    normZ (factor z k j) = (normZ z)^(2*k) := by
  rw [factor,normZ_mul,normZ_pow,normZ_pow,normZ_star,← pow_add]
  congr 1
  omega

def restNorm (p q r : ℕ) (i : Fin 3) : ℤ :=
  if i=0 then (q:ℤ)^2*(r:ℤ)^2
  else if i=1 then (p:ℤ)^4*(r:ℤ)^2
  else (p:ℤ)^4*(q:ℤ)^2

private theorem rest_norm (name : String) (i : Fin 3) (j : Fin 4)
    {p q r : ℕ} {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ)) :
    normZ (complementary name a b c i j) = restNorm p q r i := by
  have H0 : normZ (factor a 2 (namedWeights name 0 j)) = (p:ℤ)^4 := by
    simpa [na] using norm_factor a 2 (index_range name 0 j).1 (index_range name 0 j).2
  have H1 : normZ (factor b 1 (namedWeights name 1 j)) = (q:ℤ)^2 := by
    simpa [nb] using norm_factor b 1 (index_range name 1 j).1 (index_range name 1 j).2
  have H2 : normZ (factor c 1 (namedWeights name 2 j)) = (r:ℤ)^2 := by
    simpa [nc] using norm_factor c 1 (index_range name 2 j).1 (index_range name 2 j).2
  fin_cases i <;> norm_num [complementary,restNorm,normZ_mul,H0,H1,H2]

private theorem factor_unit {R : Type*} [CommRing R] (f : G →+* R) {z : G}
    (u : IsUnit (f z) ∧ IsUnit (f (star z))) (k j : ℤ) :
    IsUnit (f (factor z k j)) ∧ IsUnit (f (star (factor z k j))) := by
  simp only [factor,star_mul,star_pow,star_star,map_mul,map_pow]
  exact ⟨(u.1.pow _).mul (u.2.pow _),(u.1.pow _).mul (u.2.pow _)⟩

private theorem rest_unit (name : String) (i : Fin 3) (j : Fin 4)
    {p q r : ℕ} {a b c : G} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (f : G →+* ZMod ((if i=0 then p else if i=1 then q else r)^2)) :
    IsUnit (f (complementary name a b c i j)) ∧
      IsUnit (f (star (complementary name a b c i j))) := by
  fin_cases i
  · change IsUnit (f (factor b 1 _ * factor c 1 _)) ∧ IsUnit (f (star (factor b 1 _ * factor c 1 _)))
    simp only [star_mul,map_mul]
    have B := factor_unit f (norm_units hp hq pq nb f) 1 (namedWeights name 1 j)
    have C := factor_unit f (norm_units hp hr pr nc f) 1 (namedWeights name 2 j)
    exact ⟨B.1.mul C.1,C.2.mul B.2⟩
  · change IsUnit (f (factor a 2 _ * factor c 1 _)) ∧ IsUnit (f (star (factor a 2 _ * factor c 1 _)))
    simp only [star_mul,map_mul]
    have A := factor_unit f (norm_units hq hp pq.symm na f) 2 (namedWeights name 0 j)
    have C := factor_unit f (norm_units hq hr qr nc f) 1 (namedWeights name 2 j)
    exact ⟨A.1.mul C.1,C.2.mul A.2⟩
  · change IsUnit (f (factor a 2 _ * factor b 1 _)) ∧ IsUnit (f (star (factor a 2 _ * factor b 1 _)))
    simp only [star_mul,map_mul]
    have A := factor_unit f (norm_units hr hp pr.symm na f) 2 (namedWeights name 0 j)
    have B := factor_unit f (norm_units hr hq qr.symm nb f) 1 (namedWeights name 1 j)
    exact ⟨A.1.mul B.1,B.2.mul A.2⟩

private theorem offset_mul_nat (s : ℕ) (W : G) :
    offset ((s:G)*W)=(s:ℤ)^2*offset W := by
  simp only [offset,mul_pow]
  rw [← Nat.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,zero_mul,add_zero,Nat.cast_pow]

private theorem offset_has_scalar {s : ℕ} (a : G) (na : normZ a=(s:ℤ))
    (k : ℕ) {j : ℤ} (middle : -(k:ℤ)<j ∧ j<k) (w : G) :
    (s:ℤ)^2 ∣ offset (factor a k j*w) := by
  have scalar : (s:G)=a*star a := by
    have H := Zsqrtd.norm_eq_mul_conj a
    rwa [← normZ_eq,na,Int.cast_natCast] at H
  let m := ((k:ℤ)+j).toNat-1
  let n := ((k:ℤ)-j).toNat-1
  have m1 : ((k:ℤ)+j).toNat=m+1 := by dsimp [m]; omega
  have n1 : ((k:ℤ)-j).toNat=n+1 := by dsimp [n]; omega
  let W := a^m*(star a)^n*w
  have eq : factor a k j*w=(s:G)*W := by
    unfold factor
    rw [m1,n1,scalar,pow_succ,pow_succ]
    dsimp [W]
    ring
  refine ⟨offset W,?_⟩
  rw [eq,offset_mul_nat]

private def aligned (name : String) (a b c : G) (i : Fin 3) (j : Fin 4) : G :=
  if namedWeights name i j = -(block i : ℤ) then complementary name a b c i j
  else star (complementary name a b c i j)

private theorem aligned_norm (name : String) (a b c : G) (i : Fin 3) (j : Fin 4) :
    normZ (aligned name a b c i j)=normZ (complementary name a b c i j) := by
  unfold aligned
  split <;> simp [normZ_star]

private theorem aligned_unit {R : Type*} [CommRing R] (f : G →+* R)
    (name : String) (a b c : G) (i : Fin 3) (j : Fin 4)
    (h : IsUnit (f (complementary name a b c i j)) ∧
      IsUnit (f (star (complementary name a b c i j)))) :
    IsUnit (f (aligned name a b c i j)) := by
  unfold aligned
  split
  · exact h.1
  · exact h.2

private theorem negative_extreme_factor (a : G) (k : ℕ) :
    factor a k (-(k:ℤ)) = (star a)^(2*k) := by
  have e : ((k:ℤ)+(k:ℤ)).toNat=2*k := by omega
  simp [factor,e]

private theorem positive_extreme_factor (a : G) (k : ℕ) :
    factor a k k = a^(2*k) := by
  have e : ((k:ℤ)+(k:ℤ)).toNat=2*k := by omega
  simp [factor,e]

private theorem aligned_proj (name : String) (a b c : G) (i : Fin 3) (j : Fin 4)
    (extreme : namedWeights name i j = -(block i:ℤ) ∨ namedWeights name i j = block i) :
    PM (offset (namedWord name a b c j))
      (coord ((star (atRow a b c i))^(4*block i)) ((aligned name a b c i j)^2)) := by
  rw [decomposition name a b c i j]
  have two : (2*block i)*2=4*block i := by omega
  rcases extreme with e|e
  · left
    simp [offset,coord,aligned,e,negative_extreme_factor,mul_pow,←pow_mul,two]
  · right
    have notneg : (block i : ℤ) ≠ -(block i : ℤ) := by
      fin_cases i <;> decide
    simp only [aligned,e,positive_extreme_factor,if_neg notneg,offset,coord,mul_pow,←pow_mul,two]
    have a' : ((atRow a b c i) ^ (4*block i)) *
        (complementary name a b c i j)^2 =
        star ((star (atRow a b c i))^(4*block i) *
          (star (complementary name a b c i j))^2) := by
      simp only [star_mul,star_pow,star_star]
      ring
    rw [a'] <;> rfl

/-- Schwarz's corner bound specialized to a named matrix. The exceptional
corner is selected by a Boolean. Both physical edge orders enter through Layout. -/
theorem named_corner_height (name : String) (i : Fin 3) (exc : Bool)
    {p q r : ℕ} {a b c : G} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (middle : -(block i:ℤ)<namedWeights name i (if exc then 1 else 0) ∧
      namedWeights name i (if exc then 1 else 0)<block i)
    (extreme : ∀ j : Fin 4, j ≠ (if exc then 1 else 0) →
      namedWeights name i j = -(block i:ℤ) ∨ namedWeights name i j = block i)
    (nonzero : offset (namedWord name a b c (if exc then 1 else 0)) ≠ 0)
    (physical : Layout (offset (namedWord name a b c 0)) (offset (namedWord name a b c 1))
      (offset (namedWord name a b c 2)) (offset (namedWord name a b c 3))) :
    let s := if i=0 then p else if i=1 then q else r
    (s:ℤ)^(4*block i+8)<4*(restNorm p q r i)^2 := by
  let s := if i=0 then p else if i=1 then q else r
  let z := atRow a b c i
  let m := restNorm p q r i
  have hs : s.Prime := by fin_cases i <;> assumption
  have so : s%2=1 := by fin_cases i <;> assumption
  have nz : normZ z=(s:ℤ) := by fin_cases i <;> assumption
  obtain ⟨P⟩ := component hs so nz
  have oddp : Odd (p:ℤ) := by exact_mod_cast Nat.odd_iff.mpr po
  have oddq : Odd (q:ℤ) := by exact_mod_cast Nat.odd_iff.mpr qo
  have oddr : Odd (r:ℤ) := by exact_mod_cast Nat.odd_iff.mpr ro
  have odd : Odd m := by
    fin_cases i
    · exact (oddq.pow).mul oddr.pow
    · exact (oddp.pow).mul oddr.pow
    · exact (oddp.pow).mul oddq.pow
  have N (j : Fin 4) : normZ (aligned name a b c i j)=m :=
    (aligned_norm name a b c i j).trans (rest_norm name i j na nb nc)
  have U (j : Fin 4) : IsUnit (P.f (aligned name a b c i j)) :=
    aligned_unit P.f name a b c i j (rest_unit name i j hp hq hr pq pr qr na nb nc P.f)
  have wide : 4≤4*block i := by fin_cases i <;> decide
  have dv : (s:ℤ)^2 ∣ offset (namedWord name a b c (if exc then 1 else 0)) := by
    rw [decomposition name a b c i (if exc then 1 else 0)]
    exact offset_has_scalar z nz (block i) middle _
  cases exc
  · exact corner_from_projections hs so wide nz P (N 1) (N 2) (N 3) odd (U 1)
      physical nonzero dv (aligned_proj name a b c i 1 (extreme 1 (by decide)))
      (aligned_proj name a b c i 2 (extreme 2 (by decide)))
      (aligned_proj name a b c i 3 (extreme 3 (by decide)))
  · exact corner_from_projections hs so wide nz P (N 0) (N 2) (N 3) odd (U 0)
      (swap_corners physical) nonzero dv (aligned_proj name a b c i 0 (extreme 0 (by decide)))
      (aligned_proj name a b c i 2 (extreme 2 (by decide)))
      (aligned_proj name a b c i 3 (extreme 3 (by decide)))


/-- Every named column has a nonzero offset: its first-row index is -1 or -2.
After its scalar p is removed in the former case, the pure Gaussian prime
gives nonzero coordinates at the split component. -/
theorem named_offset_ne_zero (name : String) (j : Fin 4)
    {p q r : ℕ} {a b c : G} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1)
    (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ)) :
    offset (namedWord name a b c j) ≠ 0 := by
  let W := complementary name a b c 0 j
  obtain ⟨P⟩ := component hp po (show normZ (star a)=(p:ℤ) by rwa [normZ_star])
  have unitW : IsUnit (P.f (star W)) := (rest_unit name 0 j hp hq hr pq pr qr na nb nc P.f).2
  have E : namedWeights name 0 j=-1 ∨ namedWeights name 0 j=-2 := by
    let t : ℕ := if name.toList[1]? = some '0' then 0 else 2
    change (if (j:ℕ)=t then (-1:ℤ) else -2)=-1 ∨ (if (j:ℕ)=t then (-1:ℤ) else -2)=-2
    split <;> decide
  rw [decomposition name a b c 0 j]
  change offset (factor a 2 (namedWeights name 0 j)*W) ≠ 0
  rcases E with H | H
  · have scalar : (p:G)=a*star a := by
      have hh := Zsqrtd.norm_eq_mul_conj a
      rwa [← normZ_eq,na,Int.cast_natCast] at hh
    have H' : factor a 2 (namedWeights name 0 j)*W=(p:G)*((star a)^2*W) := by
      norm_num [H,factor,Int.toNat,scalar]
      ring
    rw [H']
    have n := (axes_of_factor hp P 2 (by decide) unitW).2
    rw [offset_mul_nat]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) n
  · simpa [offset,H,factor,Int.toNat] using (axes_of_factor hp P 4 (by decide) unitW).2

#print axioms named_corner_height
#print axioms named_offset_ne_zero
end ThreePrimeResidual.AuditStageOne
