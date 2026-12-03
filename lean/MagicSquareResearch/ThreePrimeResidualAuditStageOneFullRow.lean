import MagicSquareResearch.ThreePrimeLayoutContent

/-! The two real relations of an all-extreme middle row give different odd quotients. -/
namespace ThreePrimeResidual.Physical

private theorem orient_full {b w : G} {d E : ℤ} (h : PM d (offset w))
    (nw : normZ w=E) (odd : Odd E) (divides : b^2 ∣ w ∨ b^2 ∣ star w) :
    ∃ Z : G, Z.im=d ∧ normZ Z=E^2 ∧ Odd Z.re ∧ b^4 ∣ Z := by
  have pick : ∃ t : G, PM d (offset t) ∧ normZ t=E ∧ b^2 ∣ t := by
    rcases divides with D|D
    · exact ⟨w,h,nw,D⟩
    · have off : offset (star w) = -offset w := by simp [offset,←star_pow]
      refine ⟨star w,?_,(normZ_star _).trans nw,D⟩
      rcases h with e|e <;> simp [e,off,PM]
  obtain ⟨v,hv,N,D⟩ := pick
  have nn : normZ (v^2)=E^2 := by rw [normZ_pow,N]
  have od : Odd (v^2).re := by
    obtain ⟨l,h⟩ := odd
    refine ⟨l-v.im^2,?_⟩
    change v.re^2+v.im^2=E at N
    simp [sq,Zsqrtd.re_mul]
    linarith only [N,h]
  have dd : b^4 ∣ v^2 := by simpa only [←pow_mul,Nat.reduceMul] using pow_dvd_pow_of_dvd D 2
  rcases hv with plus|minus
  · exact ⟨v^2,plus.symm,nn,od,dd⟩
  · refine ⟨-(v^2),by simpa only [offset,Zsqrtd.im_neg] using minus.symm,?_,?_,dvd_neg.mpr dd⟩
    · rw [normZ_eq,Zsqrtd.norm_neg,←normZ_eq,nn]
    · simpa only [Zsqrtd.re_neg,odd_neg] using od

private theorem inside_real {Z : G} {E : ℤ} (pos : 0<E) (N : normZ Z=E^2)
    (nz : Z.im≠0) : -E<Z.re ∧ Z.re<E := by
  change Z.re^2+Z.im^2=E^2 at N
  have H := sq_pos_of_ne_zero nz
  apply abs_lt.mp
  apply (sq_lt_sq₀ (abs_nonneg _) pos.le).mp
  rw [sq_abs]
  linarith only [N,H]

private theorem norm_neg (z : G) : normZ (-z)=normZ z := by simp [normZ]

/-- At four extreme columns the two three-term relations have integral
quotients of different absolute values. Their oddness forces one absolute
quotient to be at least three, giving the strict opposite-block comparison. -/
theorem full_row_dominance {q : ℕ} (hq : q.Prime) (qo : q%2=1) {b : G} (nb : normZ b=q)
    {W : Fin 4 → G} {E : ℤ} (positive : 0<E) (oddE : Odd E) (norms : ∀j, normZ (W j)=E)
    (nonzero : ∀j, offset (W j)≠0)
    (layout : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (divides : ∀j, b^2 ∣ W j ∨ b^2 ∣ star (W j)) : (q:ℤ)^4 < E := by
  obtain ⟨u,v,hu,hv,hp,hm⟩ := layout
  obtain ⟨A,ai,an,ao,ad⟩ := orient_full hu (norms 0) oddE (divides 0)
  obtain ⟨B,bi,bn,bo,bd⟩ := orient_full hv (norms 1) oddE (divides 1)
  obtain ⟨C,ci,cn,co,cd⟩ := orient_full (pm_symm hp) (norms 2) oddE (divides 2)
  obtain ⟨D,di,dn,oo,dd⟩ := orient_full (pm_symm hm) (norms 3) oddE (divides 3)
  have notzero (j : Fin 4) {d : ℤ} (h : PM d (offset (W j))) : d≠0 := by
    rcases h with e|e <;> simp [e,nonzero]
  have un := notzero 0 hu
  have vn := notzero 1 hv
  have cnz := notzero 2 (pm_symm hp)
  have dnz := notzero 3 (pm_symm hm)
  have sep : |C.im| ≠ |D.im| := by
    rw [ci,di]
    intro e
    rcases abs_eq_abs.mp e with eq|eq <;> omega
  let S := A+B-C
  let T := A-B-D
  have sr : S.im=0 := by simp [S,ai,bi,ci]
  have tr : T.im=0 := by simp [T,ai,bi,di]
  have real_quotient {H : G} (hr : H.im=0) (hd : b^4 ∣ H) : (q:ℤ)^4 ∣ H.re := by
    have e : (H.re:G)=H := by ext <;> simp [hr]
    exact norm_power_dvd_real hq qo nb 4 (e.symm ▸ hd)
  obtain ⟨m,sm⟩ := real_quotient sr (dvd_sub (dvd_add ad bd) cd)
  obtain ⟨n,tn⟩ := real_quotient tr (dvd_sub (dvd_sub ad bd) dd)
  have Sodd : Odd S.re := by
    obtain ⟨i,hi⟩ := ao
    obtain ⟨j,hj⟩ := bo
    obtain ⟨k,hk⟩ := co
    refine ⟨i+j-k,?_⟩
    simp [S,hi,hj,hk]
    omega
  have Todd : Odd T.re := by
    obtain ⟨i,hi⟩ := ao
    obtain ⟨j,hj⟩ := bo
    obtain ⟨k,hk⟩ := oo
    refine ⟨i-j-k-1,?_⟩
    simp [T,hi,hj,hk]
    omega
  have qodd : Odd ((q:ℤ)^4) := (by exact_mod_cast Nat.odd_iff.mpr qo : Odd (q:ℤ)).pow
  have odd_factor {x y : ℤ} (odd : Odd x) (eq : x=(q:ℤ)^4*y) : y%2=1 := by
    rw [Int.odd_iff,eq,Int.mul_emod,Int.odd_iff.mp qodd] at odd
    simpa using odd
  have mo := odd_factor Sodd sm
  have no := odd_factor Todd tn
  have ar := inside_real positive an (ai ▸ un)
  have br := inside_real positive bn (bi ▸ vn)
  have cr := inside_real positive cn (ci ▸ cnz)
  have dr := inside_real positive dn (di ▸ dnz)
  have Sbound : |S.re| < 3*E := by rw [abs_lt]; simp [S]; omega
  have Tbound : |T.re| < 3*E := by rw [abs_lt]; simp [T]; omega
  by_contra! ge
  have qpos : 0 < (q:ℤ) := by exact_mod_cast hq.pos
  have small {k x : ℤ} (eq : x=(q:ℤ)^4*k) (bound : |x| < 3*E) : |k| < 3 := by
    rw [eq,abs_mul,abs_of_nonneg (by positivity : 0≤(q:ℤ)^4)] at bound
    by_contra! H
    have s := mul_le_mul_of_nonneg_left H (show 0≤(q:ℤ)^4 by positivity)
    linarith only [s,ge,bound]
  have msmall := abs_lt.mp (small sm Sbound)
  have nsmall := abs_lt.mp (small tn Tbound)
  have same : m=n ∨ m= -n := by omega
  rcases same with eq|eq
  · have ST : S=T := by ext <;> simp [sm,tn,eq,sr,tr]
    have zero : B+B+(-C)+D=0 := by dsimp [S,T] at ST; linear_combination ST
    exact sep (by
      have hh := FullPrime.Exceptional.midpoint_collision ((norm_neg C).trans (cn.trans bn.symm))
        (dn.trans bn.symm) zero
      simpa only [Zsqrtd.im_neg,abs_neg] using congrArg (fun z : G => |z.im|) hh)
  · have ST : S= -T := by ext <;> simp [sm,tn,eq,sr,tr]
    have zero : A+A+(-C)+(-D)=0 := by dsimp [S,T] at ST; linear_combination ST
    exact sep (by
      have hh := FullPrime.Exceptional.midpoint_collision ((norm_neg C).trans (cn.trans an.symm))
        ((norm_neg D).trans (dn.trans an.symm)) zero
      simpa only [Zsqrtd.im_neg,abs_neg] using congrArg (fun z : G => |z.im|) hh)

#print axioms full_row_dominance
end ThreePrimeResidual.Physical
