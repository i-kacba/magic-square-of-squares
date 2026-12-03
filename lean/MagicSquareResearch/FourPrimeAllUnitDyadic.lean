import MagicSquareResearch.FourPrimeSquarefreeSquare

/-! Dyadic information in the actual fourth powers of the all-unit branch. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
open MagicSquareCenter

def halfWord (a : Fin 4 → G) (v : Col) : G :=
  ∏ i, side (decide (v i=2)) (a i)

theorem halfWord_sq (a : Fin 4 → G) {v : Col} (h : ∀ i, v i≠1) :
    halfWord a v ^ 2 = word a v := by
  rw [halfWord,word,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  have aux (z : G) : ∀ d : Digit, d≠1 → side (decide (d=2)) z ^ 2 = part z d := by
    intro d H
    fin_cases d <;> simp_all [part,side]
  exact aux _ _ (h i)

theorem halfWord_norm {e p a} (H : Support e p) (A : Factors p a) (v : Col) :
    normZ (halfWord a v)=(e:ℤ) := by
  simp only [halfWord,Fin.prod_univ_four,H.center,Nat.cast_mul,normZ_mul,side_norm,A.norm]

theorem fourth_im (z : G) : (z^4).im=4*z.re*z.im*(z.re^2-z.im^2) := by
  simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring

private theorem residue (z : G) (odd : Odd (normZ z)) :
    ((z^4).im%16=0 ∧ normZ z%8=1) ∨ ((z^4).im%16=8 ∧ normZ z%8=5) := by
  let a : ZMod 16 := z.re
  let b : ZMod 16 := z.im
  have n : (normZ z : ZMod 16)=a^2+b^2 := by simp [a,b,normZ]
  have im : ((z^4).im : ZMod 16)=4*a*b*(a^2-b^2) := by simp [fourth_im,a,b]
  obtain ⟨k,hk⟩ := odd
  have parity : (8:ZMod 16)*(normZ z : ZMod 16)=8 := by
    have eq := (ZMod.intCast_eq_intCast_iff' (8*normZ z) 8 16).2 (by omega)
    simpa using eq
  rw [n] at parity
  have tab : ∀ a b : ZMod 16, 8*(a^2+b^2)=8 →
      (4*a*b*(a^2-b^2)=0 ∧ (a^2+b^2=1 ∨ a^2+b^2=9)) ∨
      (4*a*b*(a^2-b^2)=8 ∧ (a^2+b^2=5 ∨ a^2+b^2=13)) := by decide +kernel
  have tr {u v : ℤ} (e : (u:ZMod 16)=v) : u%16=v%16 := (ZMod.intCast_eq_intCast_iff' ..).mp e
  have T := tab a b parity
  rw [←im,←n] at T
  rcases T with ⟨l,r|r⟩ | ⟨l,r|r⟩
  all_goals first
    | exact Or.inl ⟨tr (v:=0) l,by have := tr (v:=1) r; omega⟩
    | exact Or.inl ⟨tr (v:=0) l,by have := tr (v:=9) r; omega⟩
    | exact Or.inr ⟨tr (v:=8) l,by have := tr (v:=5) r; omega⟩
    | exact Or.inr ⟨tr (v:=8) l,by have := tr (v:=13) r; omega⟩

private theorem center_odd {e p a} (H : Support e p) (A : Factors p a) : Odd (e:ℤ) := by
  have o i : Odd (p i:ℤ) := by exact_mod_cast Nat.odd_iff.mpr (A.odd i)
  simpa [H.center,Fin.prod_univ_four] using (((o 0).mul (o 1)).mul (o 2)).mul (o 3)

/-- All four physical displacements are fourth-power imaginary parts at the
same odd Gaussian norm. Their common residue must add to itself. -/
theorem center_residue {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (pure : ∀ j i, M j i≠1) : e%8=1 ∧ 16∣x ∧ 16∣y := by
  have common (j) := residue (halfWord a (M j)) (halfWord_norm H A _ ▸ center_odd H A)
  have align (j) : |((halfWord a (M j))^4).im|=|directions x y j| := by
    simpa only [offset,←halfWord_sq a (pure j),←pow_mul] using S j
  have each (j) : ((directions x y j)%16=0 ∧ (e:ℤ)%8=1) ∨
      ((directions x y j)%16=8 ∧ (e:ℤ)%8=5) := by
    have r := common j
    rw [halfWord_norm H A] at r
    rcases abs_eq_abs.mp (align j) with h|h <;> rw [h] at r <;> omega
  have r := each 0; have s := each 1; have t := each 2
  change (x%16=0 ∧ (e:ℤ)%8=1) ∨ (x%16=8 ∧ (e:ℤ)%8=5) at r
  change (y%16=0 ∧ (e:ℤ)%8=1) ∨ (y%16=8 ∧ (e:ℤ)%8=5) at s
  change ((x+y)%16=0 ∧ (e:ℤ)%8=1) ∨ ((x+y)%16=8 ∧ (e:ℤ)%8=5) at t
  have K : (e:ℤ)%8=1 ∧ 16∣x ∧ 16∣y := by omega
  exact ⟨by exact_mod_cast K.1,K.2⟩

/-- After orienting the two edge columns, L is the product of common blocks
and R the product of the blocks on which they differ. -/
theorem edge_split_residue {L R : G} {x y : ℤ} (l : Odd (normZ L)) (r : Odd (normZ R))
    (X : 16∣x) (Y : 16∣y) (plus : |((L*R)^4).im|=|x+y|)
    (minus : |((L*star R)^4).im|=|x-y|) : normZ R%8=1 := by
  have oddre : Odd ((L^4).re) := by
    obtain ⟨k,hk⟩ := l
    have n : L.re^2+L.im^2=2*k+1 := hk
    refine ⟨(2*k+1)*k+k-4*L.re^2*L.im^2,?_⟩
    have E : (L^4).re=(L.re^2+L.im^2)^2-8*L.re^2*L.im^2 := by
      simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
    rw [E,n]; ring
  have diff : ((L*R)^4).im-((L*star R)^4).im=2*(L^4).re*(R^4).im := by
    simp only [mul_pow,←star_pow,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star]
    ring
  have d : 32∣((L*R)^4).im-((L*star R)^4).im := by
    rcases abs_eq_abs.mp plus with h|h <;> rcases abs_eq_abs.mp minus with k|k <;> rw [h,k] <;> omega
  rw [diff] at d
  rcases residue R r with good|bad
  · exact good.2
  · obtain ⟨k,hk⟩ := oddre
    have eq : (R^4).im=16*((R^4).im/16)+8 := by omega
    rw [hk,eq] at d
    ring_nf at d
    omega

#print axioms center_residue
#print axioms edge_split_residue
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
