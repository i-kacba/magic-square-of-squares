import MagicSquareResearch.WitnessExtremePrime

/-! Inverse recovery when one column is balanced at the distinguished prime. -/

namespace ThreePrimeResidual.FullPrime.Exceptional

open Witness

theorem edge_relation {a b c d : ℤ} (h : Layout a b c d) :
    ∃ s t : Bool, a + signed s b - signed t c = 0 := by
  obtain ⟨x,y,hx,hy,hc,_⟩ := h
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hc with hc | hc <;>
    simp [Bool.exists_bool, signed] <;> omega

theorem corner_relation {a b c d : ℤ} (h : Layout a b c d) :
    ∃ s t : Bool, 2*b + signed s c + signed t d = 0 := by
  obtain ⟨x,y,_,hy,hc,hd⟩ := h
  rcases hy with hy | hy <;> rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    simp [Bool.exists_bool, signed] <;> omega

/-- A zero weighted sum of three equal norms forces the two signed edge words
to coincide. This also covers a potential zero denominator in prime recovery. -/
theorem midpoint_collision {V C D : G}
    (hc : normZ C = normZ V) (hd : normZ D = normZ V) (h : V+V+C+D = 0) : C = D := by
  have hr := congrArg Zsqrtd.re h
  have hi := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_zero, Zsqrtd.im_zero] at hr hi
  have hre : (C.re+D.re)^2 = (2*V.re)^2 := by
    rw [show C.re+D.re = -(2*V.re) by omega]
    ring
  have him : (C.im+D.im)^2 = (2*V.im)^2 := by
    rw [show C.im+D.im = -(2*V.im) by omega]
    ring
  have hnorm : (C.re-D.re)^2+(C.im-D.im)^2=0 := by
    unfold normZ at hc hd
    linear_combination 2*hc+2*hd-hre-him
  have he : (C.re-D.re)^2=0 := by nlinarith [sq_nonneg (C.re-D.re),sq_nonneg (C.im-D.im)]
  have hf : (C.im-D.im)^2=0 := by nlinarith [sq_nonneg (C.re-D.re),sq_nonneg (C.im-D.im)]
  ext
  · exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp he)
  · exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp hf)

private def cornerError (i j k : Index) (s t : Bool) : G :=
  word i + word i + signed s (word j) + signed t (word k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem kernel_corner (i : Index) :
    ∀ (j k : Index) (s t : Bool), i ≠ j → i ≠ k → j ≠ k →
      let S := cornerError i j k s t
      let n := primitiveNorm S
      let q := n.sqrt.sqrt
      S ≠ 0 ∧ (q^4 ≠ n ∨ q ≤ 1 ∨ ¬q.Coprime 1105) := by
  rcases i with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

theorem no_corner_layout {q : ℕ} (hq : q.Prime) (odd : q%2=1)
    (coprime : q.Coprime 1105) {g : G} (hn : normZ g=q)
    {i j k : Index} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (exception : ℤ) :
    ¬Layout exception (proj (g^4) (word i)) (proj (g^4) (word j)) (proj (g^4) (word k)) := by
  intro layout
  obtain ⟨s,t,hr⟩ := corner_relation layout
  have hz : proj (g^4) (cornerError i j k s t) = 0 := by
    cases s <;> cases t <;>
      simp [cornerError, signed, proj, mul_add, Zsqrtd.im_add] at hr ⊢ <;> omega
  obtain ⟨hne,test⟩ := kernel_corner i j k s t hij hik hjk
  have equality := recover_prime hq odd hn hne hz
  have square : q^4 = (q^2)^2 := by ring
  rw [equality, square, Nat.sqrt_eq', Nat.sqrt_eq'] at test
  rcases test with h | h | h
  · exact h square
  · exact (not_le_of_gt hq.one_lt) h
  · exact h coprime

#print axioms edge_relation
#print axioms corner_relation
#print axioms midpoint_collision
#print axioms no_corner_layout

end ThreePrimeResidual.FullPrime.Exceptional
