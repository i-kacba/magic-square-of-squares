import MagicSquareResearch.DoubleDepthCornerValuations
import MagicSquareResearch.SquareSignedSubsetsCore

/-! Scale-free recovery of a common depth-two direction from reduced denominators. -/
namespace MagicSquareCenter.DoubleDepthCorners

open ThreePrimeResidual PhaseRelations OffsetProductOverlap GlobalQuartet

/-- Descend actual words as well as the four observed denominators. The primitive
center is fixed by the lcm of the two corner denominators. -/
theorem primitive_denominators_and_phases {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|) :
    ∃ (d : ℕ) (u v : ℤ) (z : Fin 4 → G), 0<d ∧ Primitive (grid ((d:ℤ)^2) u v) ∧
      (grid ((d:ℤ)^2) u v).Injective2 ∧ (∀ i j, PositiveSquare (grid ((d:ℤ)^2) u v i j)) ∧
      (∀ j, (z j).norm.natAbs=d^2) ∧ (∀ j, |offset (z j)|=|directions u v j|) ∧
      torsionRelations w=torsionRelations z ∧ offsetDens e a b=offsetDens d u v ∧
      cornerLCM (offsetDens e a b)=d^2 ∧ d∣e := by
  obtain ⟨d,k,u,v,z,root,dp,prim,inj',sq',norm,fits,scales,phase⟩ :=
    AllScalesPhase.primitive_words he inj sq w wn fit
  have kq : (k:ℚ)≠0 := by
    exact_mod_cast (show k≠0 by intro h; simp [root,h] at he)
  have equal : offsetDens e a b=offsetDens d u v := by
    funext j
    apply congrArg Rat.den
    dsimp only [normalizedCorner]
    rw [scales j,root]
    push_cast
    rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 kq)]
  refine ⟨d,u,v,z,dp,prim,inj',sq',norm,fits,by simp only [torsionRelations,phase],equal,?_,root ▸ dvd_mul_left d k⟩
  rw [equal]
  exact (center_sq_eq_lcm_den dp prim).symm

/-- A drop from the full exponent on either edge forces the prime to be 1 mod 8. -/
theorem edge_drop_mod_eight {d t : ℕ} {u v : ℤ} (hd : 0<d) (ht : t.Prime)
    (prim : Primitive (grid ((d:ℤ)^2) u v)) (inj : (grid ((d:ℤ)^2) u v).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((d:ℤ)^2) u v i j)) {j : Fin 4} (edge : 2≤j.val)
    (drop : (offsetDens d u v j).factorization t < 2*d.factorization t) : t%8=1 := by
  rw [denominator_exponent hd inj] at drop
  have td := Nat.dvd_of_factorization_pos (n:=d) (p:=t) (by omega)
  have tv := Nat.dvd_of_factorization_pos (n:=(directions u v j).natAbs) (p:=t) (by omega)
  have div := Int.natCast_dvd.mpr tv
  apply primitive_center_edge_prime_mod_eight ht td prim sq
  have i : j=2 ∨ j=3 := by omega
  rcases i with rfl|rfl
  · exact Or.inl div
  · exact Or.inr div

/-- Simultaneous denominator exponents two at the two repeated primes
force a physical edge. The optional fourth-power test uses only the other
three denominator exponents at the simple prime. -/
theorem shared_denominator_all_scales {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e p q r : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (j : Fin 4) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    cornerLCM D=(p^2*q^2*r)^2 → (D j).factorization p=2 → (D j).factorization q=2 →
    2≤j.val ∧ p%8=1 ∧ q%8=1 ∧
      ((∀ t, t≠j → (D t).factorization r=2) → SharedEdge.PrimeConditions p q) := by
  intro D lcm vp vq
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨w,W,F⟩ := SquareSignedSubsets.exact_grid_words (board ▸ sq)
  obtain ⟨d,u,v,z,dp,prim,inj,square,_,_,_,E,L,_⟩ :=
    primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w W (fun t => congrArg abs (F t))
  change D=offsetDens d u v at E
  change cornerLCM D=d^2 at L
  have root : d=p^2*q^2*r := Nat.pow_left_injective (by decide : 2≠0) (L.symm.trans lcm)
  have depth := three_prime_depths root hp hq hr
  have vp' : d.factorization p=2 := by simp [depth,pq,pr]
  have vq' : d.factorization q=2 := by simp [depth,pq.symm,qr]
  have vr' : d.factorization r=1 := by simp [depth,pr.symm,qr.symm]
  have val (t : ℕ) (l : Fin 4) := denominator_exponent dp inj t l
  have obs (t : ℕ) (l : Fin 4) : (D l).factorization t =
      2*d.factorization t - (directions u v l).natAbs.factorization t := by rw [E,val]
  have P := obs p j
  have Q := obs q j
  rw [vp',vp] at P
  rw [vq',vq] at Q
  have vi : (directions u v j).natAbs.factorization p=2 := by omega
  have vj : (directions u v j).natAbs.factorization q=2 := by omega
  have S := shared_offset (grid_lines ((d:ℤ)^2) u v) inj square (e:=d) rfl root hp hq hr pq pr qr j
  have a0 : grid ((d:ℤ)^2) u v 0 0-grid ((d:ℤ)^2) u v 1 1=u := by simp [grid]
  have b0 : grid ((d:ℤ)^2) u v 0 2-grid ((d:ℤ)^2) u v 1 1=v := by simp [grid]
  simp only [a0,b0] at S
  obtain ⟨edge,p8,q8,test⟩ := S vi vj
  refine ⟨edge,p8,q8,fun other => test ?_⟩
  intro t ne f
  have vr := obs r t
  rw [other t ne,vr'] at vr
  have pos := hr.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr (direction_ne_zero inj t))
    (Int.natCast_dvd.mp f)
  omega

#print axioms primitive_denominators_and_phases
#print axioms edge_drop_mod_eight
#print axioms shared_denominator_all_scales
end MagicSquareCenter.DoubleDepthCorners
