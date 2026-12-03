import MagicSquareResearch.ThreePrimeSharedEdgeJointProjections

/-! The two-prime skew gap for the same signed comparison word. -/
namespace ThreePrimeResidual.SharedEdge.JointInterior
open ThreePrimeResidual.SharedEdge.Balanced (Sign)

private theorem norm_minus (Z : G) : normZ (2*Z-star Z)=Z.re^2+9*Z.im^2 := by
  simp [normZ,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem norm_plus (Z : G) : normZ (2*Z+star Z)=Z.im^2+9*Z.re^2 := by
  simp [normZ,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem skew_gap {b s : ℤ} (bp : 0<b) (bo : Odd b) (b3 : ¬(3:ℤ)∣b) (so : Odd s)
    {Z : G} (N : normZ Z=s^2) (axes : Z.re≠0 ∧ Z.im≠0)
    {d : ℤ} (S : Sign d) (D : b^2∣normZ (2*Z-(d:G)*star Z)) : 6*b^2<s^2 := by
  by_contra! h
  rcases S with h'|h'
  · rw [h',Int.cast_one,one_mul,norm_minus] at D
    exact StageSeven.no_small_skew_norm bp bo b3 so axes.1 axes.2 N D h
  · rw [h',Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add,norm_plus] at D
    exact StageSeven.no_small_skew_norm bp bo b3 so axes.2 axes.1
      (by unfold normZ at N; linarith only [N]) D h

private theorem skew_flip {Z : G} {d : ℤ} (S : Sign d) :
    normZ (Z-(d:G)*(2*star Z))=normZ (2*star Z-(d:G)*Z) := by
  rcases S with rfl|rfl
  · rw [Int.cast_one,one_mul,one_mul,←neg_sub]
    simp [normZ]
    ring
  · simp only [Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add]
    rw [add_comm]

/-- A doubled comparison at two distinct moduli has the skew norm gap
for their product. -/
theorem skew_product_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (p5 : 5≤p) (r5 : 5≤r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {Q : G} (NQ : normZ Q=q) {e : Fin 3 → ℤ} {i j : Fin 3}
    (ne : i≠j) (w : i=2 ∨ j=2) (S : Sign (e i*e j))
    (D : (↑((p*r)^2):ℤ)∣normZ (comparisonWord Q e i j)) :
    6*((p:ℤ)*(r:ℤ))^2<(q:ℤ)^8 := by
  let Z := Q^8
  have axes := SharedCornerBalanced.prime_axes hq qo NQ (by decide : 0<8)
  have N : normZ Z=((q:ℤ)^4)^2 := by simp only [Z,normZ_pow,NQ,←pow_mul,Nat.reduceMul]
  have bp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have br : (0:ℤ)<r := by exact_mod_cast hr.pos
  have a3 (n : ℕ) (hn : n.Prime) (n5 : 5≤n) : ¬(3:ℤ)∣(n:ℤ) := by
    intro h
    have d : 3∣n := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).mp d
    omega
  have b3 : ¬(3:ℤ)∣(p:ℤ)*(r:ℤ) := fun h =>
    ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_mul.mp h).elim
      (a3 p hp p5) (a3 r hr r5)
  have op : Odd (p:ℤ) := by exact_mod_cast Nat.odd_iff.mpr po
  have oq : Odd (q:ℤ) := by exact_mod_cast Nat.odd_iff.mpr qo
  have or' : Odd (r:ℤ) := by exact_mod_cast Nat.odd_iff.mpr ro
  suffices H : 6*((p:ℤ)*(r:ℤ))^2<((q:ℤ)^4)^2 by
    simpa only [←pow_mul,Nat.reduceMul] using H
  rcases w with rfl|rfl
  · have D' : ((p:ℤ)*(r:ℤ))^2∣normZ (Z-((e 2*e j:ℤ):G)*(2*star Z)) := by
      simpa only [comparisonWord,show coefficient j=1 by simp [coefficient,ne.symm],
        show coefficient 2=2 by decide,Int.cast_one,Int.cast_ofNat,one_mul,Int.cast_mul,
        mul_assoc,Nat.cast_pow,Nat.cast_mul,Z] using D
    rw [skew_flip S] at D'
    exact skew_gap (mul_pos bp br) (op.mul or') b3 oq.pow ((normZ_star _).trans N)
      ⟨axes.1,by rw [Zsqrtd.im_star]; exact neg_ne_zero.mpr axes.2⟩ S (by simpa only [star_star] using D')
  · have D' : ((p:ℤ)*(r:ℤ))^2∣normZ (2*Z-((e i*e 2:ℤ):G)*star Z) := by
      simpa only [comparisonWord,show coefficient i=1 by simp [coefficient,ne],
        show coefficient 2=2 by decide,Int.cast_ofNat,mul_one,Nat.cast_pow,Nat.cast_mul,Z] using D
    exact skew_gap (mul_pos bp br) (op.mul or') b3 oq.pow N axes S D'

#print axioms skew_product_bound
end ThreePrimeResidual.SharedEdge.JointInterior

