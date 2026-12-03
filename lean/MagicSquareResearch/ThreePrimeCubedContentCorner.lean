import MagicSquareResearch.ThreePrimeCubedContentCertificate

/-! The exceptional-corner inequality for a cubed center block. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical FullPrime
open Physical.Binary.ThreeBlock
open AuditStageOne hiding block

def rowPrime (D : PrimeWords) (i : Fin 3) : ℕ := ![D.p,D.q,D.r] i

def restNorm (D : PrimeWords) (i : Fin 3) : ℤ :=
  ![(D.q:ℤ)^2*D.r^2,(D.p:ℤ)^6*D.r^2,(D.p:ℤ)^6*D.q^2] i

private def rowBlock (D : PrimeWords) (I : Indices) (j : Fin 4) (i : Fin 3) : G :=
  block (generators D i) (2*exponents i) (I j i)

private def rest (D : PrimeWords) (I : Indices) (i : Fin 3) (j : Fin 4) : G :=
  ![rowBlock D I j 1 * rowBlock D I j 2, rowBlock D I j 0 * rowBlock D I j 2,
    rowBlock D I j 0 * rowBlock D I j 1] i

private theorem splitWord (D : PrimeWords) (I : Indices) (i : Fin 3) (j : Fin 4) :
    words D I j = rowBlock D I j i * rest D I i j := by
  fin_cases i
  · change rowBlock D I j 0 * rowBlock D I j 1 * rowBlock D I j 2 = _
    change _ = rowBlock D I j 0 * (rowBlock D I j 1 * rowBlock D I j 2)
    ac_rfl
  · change rowBlock D I j 0 * rowBlock D I j 1 * rowBlock D I j 2 =
        rowBlock D I j 1 * (rowBlock D I j 0 * rowBlock D I j 2)
    ac_rfl
  · change rowBlock D I j 0 * rowBlock D I j 1 * rowBlock D I j 2 =
        rowBlock D I j 2 * (rowBlock D I j 0 * rowBlock D I j 1)
    ac_rfl

private theorem rowNorm (D : PrimeWords) (i : Fin 3) :
    normZ (generators D i) = rowPrime D i := by
  fin_cases i
  · exact D.na
  · exact D.nb
  · exact D.nc

private theorem rowBlockNorm (D : PrimeWords) {I : Indices} (range : InRange I)
    (j : Fin 4) (i : Fin 3) :
    normZ (rowBlock D I j i) = (rowPrime D i : ℤ)^(2*exponents i) := by
  rw [rowBlock,block_norm _ (range j i),rowNorm]

private theorem rest_norm (D : PrimeWords) {I : Indices} (range : InRange I)
    (i : Fin 3) (j : Fin 4) : normZ (rest D I i j) = restNorm D i := by
  fin_cases i
  · exact (normZ_mul _ _).trans (congrArg₂ (· * ·) (rowBlockNorm D range j 1) (rowBlockNorm D range j 2))
  · exact (normZ_mul _ _).trans (congrArg₂ (· * ·) (rowBlockNorm D range j 0) (rowBlockNorm D range j 2))
  · exact (normZ_mul _ _).trans (congrArg₂ (· * ·) (rowBlockNorm D range j 0) (rowBlockNorm D range j 1))

private theorem block_units {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (ne : s≠t) {z : G}
    (N : normZ z=t) (f : G →+* ZMod (s^2)) (n k : ℕ) :
    IsUnit (f (block z n k)) ∧ IsUnit (f (star (block z n k))) := by
  obtain ⟨A,B⟩ := norm_units hs ht ne N f
  simp only [block,star_mul,star_pow,star_star,map_mul,map_pow]
  exact ⟨(A.pow k).mul (B.pow (n-k)),(A.pow (n-k)).mul (B.pow k)⟩

private theorem rest_units (D : PrimeWords) (I : Indices) (i : Fin 3) (j : Fin 4)
    (f : G →+* ZMod ((rowPrime D i)^2)) :
    IsUnit (f (rest D I i j)) ∧ IsUnit (f (star (rest D I i j))) := by
  have mul {x y : G} {t : ℕ} {F : G →+* ZMod t}
      (a : IsUnit (F x) ∧ IsUnit (F (star x))) (b : IsUnit (F y) ∧ IsUnit (F (star y))) :
      IsUnit (F (x*y)) ∧ IsUnit (F (star (x*y))) := by
    simpa only [star_mul,map_mul] using And.intro (a.1.mul b.1) (b.2.mul a.2)
  fin_cases i
  · exact mul (block_units D.hp D.hq D.pq D.nb f 2 _) (block_units D.hp D.hr D.pr D.nc f 2 _)
  · exact mul (block_units D.hq D.hp D.pq.symm D.na f 6 _) (block_units D.hq D.hr D.qr D.nc f 2 _)
  · exact mul (block_units D.hr D.hp D.pr.symm D.na f 6 _) (block_units D.hr D.hq D.qr.symm D.nb f 2 _)

private def aligned (D : PrimeWords) (I : Indices) (i : Fin 3) (j : Fin 4) : G :=
  if I j i=0 then rest D I i j else star (rest D I i j)

private theorem projected (D : PrimeWords) (I : Indices) (i : Fin 3) (j : Fin 4)
    (extreme : I j i=0 ∨ I j i=2*exponents i) :
    PM (offset (words D I j))
      (coord ((star (generators D i))^(4*exponents i)) ((aligned D I i j)^2)) := by
  rw [splitWord D I i j]
  have two : (2*exponents i)*2=4*exponents i := by omega
  rcases extreme with E|E
  · left
    simp [offset,coord,aligned,rowBlock,block,E,mul_pow,←pow_mul,two]
  · right
    have ne : 2*exponents i≠0 := by fin_cases i <;> decide
    simp only [aligned,rowBlock,block,E,if_neg ne,Nat.sub_self,pow_zero,mul_one,
      offset,coord,mul_pow,←pow_mul,two]
    rw [show (generators D i)^(4*exponents i)*(rest D I i j)^2 =
        star ((star (generators D i))^(4*exponents i)*(star (rest D I i j))^2) by
      simp only [star_mul,star_pow,star_star,mul_comm]]
    exact Zsqrtd.im_star _

theorem corner_bound (D : PrimeWords) {I : Indices} (range : InRange I)
    (L : HasLayout D I) (nz : HasNonzero D I) (i : Fin 3) (right : Bool)
    (middle : let j : Fin 4 := if right then 1 else 0
      0<I j i ∧ I j i<2*exponents i)
    (extreme : ∀ j : Fin 4, j ≠ (if right then 1 else 0) → I j i=0 ∨ I j i=2*exponents i) :
    (rowPrime D i:ℤ)^(4*exponents i+8)<4*(restNorm D i)^2 := by
  have hs : (rowPrime D i).Prime := by
    fin_cases i
    · exact D.hp
    · exact D.hq
    · exact D.hr
  have so : rowPrime D i % 2 = 1 := by
    fin_cases i
    · exact D.po
    · exact D.qo
    · exact D.ro
  have nn := rowNorm D i
  obtain ⟨P⟩ := component hs so nn
  have odd : Odd (restNorm D i) := by
    fin_cases i
    · exact (odd_prime D.qo).pow.mul (odd_prime D.ro).pow
    · exact (odd_prime D.po).pow.mul (odd_prime D.ro).pow
    · exact (odd_prime D.po).pow.mul (odd_prime D.qo).pow
  have N (j : Fin 4) : normZ (aligned D I i j) = restNorm D i := by
    unfold aligned
    split <;> simpa only [normZ_star] using rest_norm D range i j
  have U (j : Fin 4) : IsUnit (P.f (aligned D I i j)) := by
    obtain ⟨u,v⟩ := rest_units D I i j P.f
    unfold aligned
    split <;> assumption
  have wide : 4≤4*exponents i := by fin_cases i <;> decide
  let j : Fin 4 := if right then 1 else 0
  have dv : (rowPrime D i:ℤ)^2 ∣ offset (words D I j) := by
    apply FullPrime.rational_square_divides_offset
    rw [splitWord D I i j]
    apply dvd_mul_of_dvd_left
    have eq : (rowPrime D i:G) = generators D i * star (generators D i) := by
      rw [←Int.cast_natCast,←nn,normZ_eq,Zsqrtd.norm_eq_mul_conj]
    rw [eq,rowBlock,block]
    change 0<I j i ∧ I j i<2*exponents i at middle
    exact mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
  cases right
  · exact corner_from_projections hs so wide nn P (N 1) (N 2) (N 3) odd (U 1)
      L (nz 0) dv (projected D I i 1 (extreme 1 (by decide)))
      (projected D I i 2 (extreme 2 (by decide))) (projected D I i 3 (extreme 3 (by decide)))
  · exact corner_from_projections hs so wide nn P (N 0) (N 2) (N 3) odd (U 0)
      (swap_corners L) (nz 1) dv (projected D I i 0 (extreme 0 (by decide)))
      (projected D I i 2 (extreme 2 (by decide))) (projected D I i 3 (extreme 3 (by decide)))

#print axioms corner_bound
end ThreePrimeResidual.CubedContent
