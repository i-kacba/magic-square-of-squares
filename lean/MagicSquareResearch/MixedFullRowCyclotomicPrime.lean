import MagicSquareResearch.MixedFullRowCyclotomicRows
import MagicSquareResearch.MixedPairResultant

/-! Individual p⁴ divisors of the actual mixed-pair cubics, and the mod-seven obstruction. -/
namespace MagicSquareCenter.MixedFullRow
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary SquarefreeDoublePair

variable {ι : Type*} [Fintype ι]

theorem cell_norm (A : ι → G) (tag : ι → Fin 4) (sign : Fin 4 → Bool) (j : Fin 4) :
    normZ (cell A tag sign j)=(∏ i, normZ (A i))^4 := by
  have prod (f : ι → G) : normZ (∏ i, f i)=∏ i, normZ (f i) := by
    let N : G →* ℤ := Zsqrtd.normMonoidHom
    have H := map_prod N f Finset.univ
    change (∏ i, f i).norm=∏ i, (f i).norm at H
    simpa only [normZ_eq] using H
  have E : ∀ i, normZ ((part (A i) (pattern j (tag i)))^2)=(normZ (A i))^4 := by
    intro i
    rw [normZ_pow,part_norm,←pow_mul]
  have neg (z : G) : normZ (-z)=normZ z := by simp only [normZ_eq,Zsqrtd.norm_neg]
  cases h : sign j <;> simp only [cell,h,Bool.false_eq_true,if_false,if_true,neg,prod,E] <;> exact Finset.prod_pow ..

/-- At every prime of a full row, select the split component killing the heavy corner.
The same globally signed cells and the same rational trace apply to both types. -/
theorem full_prime (A : ι → G) (tag : ι → Fin 4) (sign : Fin 4 → Bool) (lo hi : Bool)
    (pos : sign (light lo)=sign (light (!lo)))
    (sum : (cell A tag sign (heavy (!hi))).im=(cell A tag sign (heavy hi)).im+(cell A tag sign (light lo)).im)
    (diff : (cell A tag sign (light (!lo))).im=(cell A tag sign (heavy hi)).im-(cell A tag sign (light lo)).im)
    (i : ι) {p : ℕ} (prime : p.Prime) (p4 : p%4=1) (N : normZ (A i)=p)
    (cop : ∀ k, k≠i → p.Coprime (normZ (A k)).natAbs) (full : tag i=2 ∨ tag i=3)
    {n d : ℤ} (NZ : (∏ k, normZ (A k))≠0)
    (rat : n*normZ (cell A tag sign (heavy hi))=d*((cell A tag sign (heavy hi))*(cell A tag sign (heavy (!hi)))).re) :
    (p:ℤ)^4 ∣ (if sameSide lo hi (tag i) then mixedLeftCubic n d else mixedRightCubic n d) ∧
    (sameSide lo hi (tag i)=true → p%7=1 ∨ p%7=6) := by
  let W := ofCells A tag sign lo hi pos sum diff
  let same := sameSide lo hi (tag i)
  obtain ⟨f,F⟩ := full_face A tag sign i prime (by omega) N cop full hi
  have table : ∀ (l h : Bool) (t : Fin 4), (t=2 ∨ t=3) →
      decide (pattern (heavy (!h)) t=pattern (heavy h) t)=false ∧
      decide (pattern (light (!l)) t=pattern (heavy h) t)= !sameSide l h t := by decide +kernel
  obtain ⟨v,y⟩ := table lo hi _ full
  have U := F (heavy hi)
  have V := F (heavy (!hi))
  have X := (F (light lo)).1
  have Y := (F (light (!lo))).1
  simp only [decide_true,Bool.not_true,side,if_true,Bool.false_eq_true,if_false] at U
  simp only [v,Bool.not_false,side,Bool.false_eq_true,if_false,if_true] at V
  change f (side same W.X)=0 at X
  change f (side (decide (pattern (light (!lo)) (tag i)=pattern (heavy hi) (tag i))) W.Y)=0 at Y
  rw [y] at Y
  have Y' : (if same then f (star W.Y) else f W.Y)=0 := by
    cases B : same <;> simpa only [←show same=sameSide lo hi (tag i) from rfl,B,side,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] using Y
  have X' : (if same then f W.X else f (star W.X))=0 := by
    cases B : same <;> simpa only [B,side,Bool.false_eq_true,if_true,if_false] using X
  obtain ⟨h,hu,H,C⟩ := local_cubic f W U.1 V.1 U.2 V.2 same X' Y'
  have nv : normZ W.V=normZ W.U := (cell_norm ..).trans (cell_norm ..).symm
  have nu : normZ W.U≠0 := by
    change normZ (cell A tag sign (heavy hi))≠0
    rw [cell_norm]; exact pow_ne_zero 4 NZ
  have tr := trace_identity nv nu rat
  have T := local_trace f W hu U.2 H tr same C
  have dv : p ∣ (p^2)^2 := (dvd_pow_self p (by decide : 2≠0)).trans (dvd_pow_self _ (by decide : 2≠0))
  constructor
  · have Z : (((if same then mixedLeftCubic n d else mixedRightCubic n d):ℤ):ZMod ((p^2)^2))=0 := by
      cases B : same <;> simpa [B,K,L,mixedLeftCubic,mixedRightCubic] using T
    simpa only [Nat.cast_pow,←pow_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp Z
  · intro S
    change same=true at S
    simp only [S,if_true] at C
    let red := ZMod.castHom dv (ZMod p)
    apply cyclotomic_prime prime (by omega) (h:=red h)
    simpa only [cyc,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_zero] using congrArg red C

/-- Since both types occur, one and the same globally chosen placement selects
a cyclotomic prime and a distinct prime for the other factor. -/
theorem both_types {e : ℕ} (tag : e.primeFactors → Fin 4) (onto : Function.Surjective tag)
    (lo hi : Bool) {n d : ℤ}
    (rows : ∀ i : e.primeFactors, (tag i=2 ∨ tag i=3) →
      ((i:ℕ):ℤ)^4 ∣ (if sameSide lo hi (tag i) then mixedLeftCubic n d else mixedRightCubic n d) ∧
      (sameSide lo hi (tag i)=true → (i:ℕ)%7=1 ∨ (i:ℕ)%7=6)) :
    ∃ i j : e.primeFactors, i≠j ∧ ((i:ℕ):ℤ)^4 ∣ mixedLeftCubic n d ∧
      ((j:ℕ):ℤ)^4 ∣ mixedRightCubic n d ∧ ((i:ℕ)%7=1 ∨ (i:ℕ)%7=6) := by
  obtain ⟨i,I⟩ := onto 2
  obtain ⟨j,J⟩ := onto 3
  have ne : i≠j := fun eq => (by decide : (2:Fin 4)≠3) (I.symm.trans ((congrArg tag eq).trans J))
  have a := rows i (Or.inl I)
  have b := rows j (Or.inr J)
  obtain ⟨A,B⟩ := assignment lo hi
  rw [I,A] at a
  rw [J,B] at b
  by_cases H : lo=hi
  · simp [H] at a b
    exact ⟨i,j,ne,a.1,b,a.2⟩
  · simp [H] at a b
    exact ⟨j,i,ne.symm,b.1,a,b.2⟩

#print axioms full_prime
#print axioms both_types
end MagicSquareCenter.MixedFullRow
