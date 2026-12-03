import MagicSquareResearch.ThreePrimeResidualEFCQuotient
import MagicSquareResearch.ThreePrimeResidualEFCFinite
import MagicSquareResearch.ThreePrimeResidualGrid

/-! The EFC exclusions in the canonical matrix and nine-square grid conventions. -/
namespace ThreePrimeResidual.EFC
open MagicSquareCenter

def weights (t : Bool) : Fin 3 → Fin 4 → ℤ :=
  ![![-2,-2,-1,-2], ![-1,1,-1,1], ![0,-1,if t then 1 else -1,1]]

def column (t : Bool) (a b c : G) (j : Fin 4) :=
  factor a 2 (weights t 0 j) * factor b 1 (weights t 1 j) * factor c 1 (weights t 2 j)

private theorem columns_eq (t : Bool) (a b c : G) :
    column t a b c = ![w0 a b c,w1 a b c,w2 t a b c,w3 a b c] := by
  funext j
  fin_cases j <;> cases t
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^1 * (star c)^1) = w0 a b c
    simp [w0]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^1 * (star c)^1) = w0 a b c
    simp [w0]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^0 * (star c)^2) = w1 a b c
    simp [w1]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^0 * (star c)^2) = w1 a b c
    simp [w1]
  · change (a^1 * (star a)^3) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = w2 false a b c
    simp [w2]
  · change (a^1 * (star a)^3) * (b^0 * (star b)^2) * (c^2 * (star c)^0) = w2 true a b c
    simp [w2]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^2 * (star c)^0) = w3 a b c
    simp [w3]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^2 * (star c)^0) = w3 a b c
    simp [w3]

private theorem fourth_eq (s : Bool) (c : G) :
    fourthSkewNorm s c.re.natAbs c.im.natAbs = (normZ (skewTerm 2 s (c^4))).natAbs := by
  have re : (c^4).re=c.re^4-6*c.re^2*c.im^2+c.im^4 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  have im : (c^4).im=4*c.re*c.im*(c.re^2-c.im^2) := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  cases s <;> simp only [fourthSkewNorm,skew_norm,re,im,Int.natCast_natAbs,sq_abs,
    Bool.false_eq_true,if_false,if_true] <;> congr 1 <;> norm_num <;> ring

theorem excluded {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (r4 : r%4=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) : ¬ Realizes t a b c := by
  intro h
  have ro : r%2=1 := by omega
  obtain ⟨P⟩ := component hp po na
  obtain ⟨R⟩ := component hr ro nc
  have pb := norm_units hp hq pq nb P.f
  have ra := norm_units hr hp pr.symm na R.f
  have rb := norm_units hr hq qr.symm nb R.f
  have S := skew t h P pb.1
  have A := axis t h R ra.1 ra.2 rb.1 rb.2
  obtain ⟨s,l,L,pos,cap,_,u,du⟩ := effective hp hr pr po ro na nc P R S A
  have rle := small_r hr pos cap u du
  have nn : c.re.natAbs^2 + c.im.natAbs^2=r := by
    have H := nc
    change c.re^2+c.im^2=(r:ℤ) at H
    exact_mod_cast (show (c.re.natAbs:ℤ)^2+(c.im.natAbs:ℤ)^2=(r:ℤ) by simpa only [Int.natCast_natAbs,sq_abs] using H)
  have size {x y : ℕ} (eq : x^2+y^2=r) : x≤3 := by nlinarith only [eq,rle,Nat.zero_le (y^2)]
  have both := congrArg (fun z => (normZ z).natAbs) L
  simp only [normZ_mul,normZ_pow,na,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at both
  apply finite_endpoint (p:=p) (size nn) (size (show c.im.natAbs^2 + c.re.natAbs^2 = r by simpa only [add_comm] using nn)) nn hr r4 rle
    (Int.natAbs_pos.mpr pos.ne') (by omega : (normZ l).natAbs≤81) s
  exact (fourth_eq s c).trans both

private theorem physical_layout {a b c d x y : ℤ}
    (corners : SamePair |a| |b| |x| |y|) (edges : SamePair |c| |d| |x+y| |x-y|) :
    Layout a b c d := by
  have oriented {u v : ℤ} (ha : |u|=|a|) (hb : |v|=|b|)
      (hc : SamePair |c| |d| |u+v| |u-v|) : Layout a b c d := by
    rcases hc with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact ⟨u,v,abs_eq_abs.mp ha,abs_eq_abs.mp hb,abs_eq_abs.mp hc,abs_eq_abs.mp hd⟩
    · refine ⟨u,-v,abs_eq_abs.mp ha,abs_eq_abs.mp (by simpa only [abs_neg] using hb),?_,?_⟩
      · exact abs_eq_abs.mp (by simpa only [sub_eq_add_neg] using hc)
      · exact abs_eq_abs.mp (by simpa only [sub_neg_eq_add] using hd)
  rcases corners with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact oriented ha.symm hb.symm edges
  · exact oriented ha.symm hb.symm (by simpa only [add_comm y x,abs_sub_comm y x] using edges)


/-- Neither EFC matrix realizes the two corner pairs and the two edge pairs of a primitive square grid. -/
theorem primitive_grid_avoids_efc {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (primitive : Primitive (grid ((e:ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) :
    let d := fun j => |offset (column t a b c j)|
    ¬ (SamePair (d 0) (d 1) |x| |y| ∧ SamePair (d 2) (d 3) |x+y| |x-y|) := by
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have P := primitive_center_prime_mod_four hp pe primitive squares
  have R := primitive_center_prime_mod_four hr re primitive squares
  dsimp only
  rw [columns_eq]
  rintro ⟨corners,edges⟩
  exact excluded hp hq hr pq pr qr (by omega) R na nb nc t (physical_layout corners edges)


#check primitive_grid_avoids_efc
#print axioms excluded
#print axioms primitive_grid_avoids_efc
end ThreePrimeResidual.EFC
