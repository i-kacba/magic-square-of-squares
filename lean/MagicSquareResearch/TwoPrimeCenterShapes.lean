import MagicSquareResearch.TwoPrimeCenterEncoding
import MagicSquareResearch.ThreePrimeLayoutContent

/-! Common-factor bounds and the two common extreme orientations. -/
namespace TwoPrimeCenter

open MagicSquareCenter ThreePrimeResidual ThreePrimeResidual.Physical FullPrime

variable {p q k l : ℕ} {x y : ℤ}

private theorem layout (S : Encoding p q k l x y) :
    Layout (offset (S.word 0)) (offset (S.word 1)) (offset (S.word 2)) (offset (S.word 3)) := by
  refine ⟨x,y,?_,?_,?_,?_⟩
  · exact abs_eq_abs.mp (S.fits 0).symm
  · exact abs_eq_abs.mp (S.fits 1).symm
  · exact abs_eq_abs.mp (S.fits 2)
  · exact abs_eq_abs.mp (S.fits 3)

theorem retained_ne (o : Fin 4) (j : Fin 3) : retained o j≠o := by
  fin_cases o <;> fin_cases j <;> decide

theorem regular_except {r : Fin 4 → Prop}
    (one : ∀ i j, ¬r i → ¬r j → i=j) : ∃ o, ∀ j, j≠o → r j := by
  classical
  by_cases h : ∃ o, ¬r o
  · obtain ⟨o,ho⟩ := h
    exact ⟨o,fun j ne => by by_contra hj; exact ne (one j o hj ho)⟩
  · exact ⟨0,fun j _ => by by_contra hj; exact h ⟨j,hj⟩⟩

theorem prime_floor {p : ℕ} (hp : p.Prime) (mod4 : p%4=1) : 5≤p := by
  have := hp.two_le
  omega

/-- The first block's extreme factor appears on three of the four words. -/
theorem first_height (hp : p.Prime) (hq : q.Prime) (S : Encoding p q k l x y) :
    (p:ℤ)^(2*k)<3*(q:ℤ)^(2*l) := by
  obtain ⟨o,ho⟩ := regular_except S.pOne
  let g := S.a^(2*k)
  let P := (p:ℤ)^k
  let Q := (q:ℤ)^l
  have pp := StageTwo.positive_prime hp
  have qp := StageTwo.positive_prime hq
  have po : p%2=1 := by have := S.p4; omega
  have qo : q%2=1 := by have := S.q4; omega
  have np : normZ g=P^2 := by rw [normZ_pow,S.na]; simp only [P,←pow_mul,Nat.mul_comm k 2]
  have npq (j : Fin 4) : normZ (S.word j)=P^2*Q^2 := by
    rw [Encoding.word,normZ_mul,block_norm S.na k (S.pk j),block_norm S.nb l (S.ql j)]
    simp only [P,Q,←pow_mul,Nat.mul_comm k 2,Nat.mul_comm l 2]
  have oddP : Odd P := (StageTwo.odd_prime po).pow
  have oddQ : Odd Q := (StageTwo.odd_prime qo).pow
  have nz (j : Fin 4) : offset (S.word j)≠0 := by
    intro h
    have F : |offset (S.word j)|=|directions x y j| := S.fits j
    rw [h,abs_zero] at F
    exact S.nz j (abs_eq_zero.mp F.symm)
  have div (j : Fin 3) : g∣S.word (retained o j) ∨ g∣star (S.word (retained o j)) := by
    rcases block_regular (z:=S.a) (ho _ (retained_ne o j)) with l|r
    · left; rw [Encoding.word,l]; exact dvd_mul_right _ _
    · right; rw [Encoding.word,r,star_mul,star_star]; exact dvd_mul_left _ _
  have bound := layout_common_factor (g:=g) (primitive_gaussian_power hp po S.na (2*k))
    (np ▸ oddP.pow : Odd (normZ g))
    (show 0<P^2*Q^2 by dsimp [P,Q]; positivity)
    (oddP.pow.mul oddQ.pow) npq nz (layout S) o div
  rw [np] at bound
  have broad : (P^2)^2 < 3*(P^2*Q^2) := by
    apply bound.trans_le
    exact mul_le_mul_of_nonneg_right (by split <;> norm_num) (by positivity)
  have reduced : P^2<3*Q^2 := by
    apply lt_of_mul_lt_mul_left (a:=P^2) _ (by dsimp [P]; positivity)
    nlinarith only [broad]
  simpa only [P,Q,←pow_mul,Nat.mul_comm k 2,Nat.mul_comm l 2] using reduced

def Encoding.extremeP (S : Encoding p q k l x y) := (S.a^(2*k))^2
def Encoding.extremeQ (S : Encoding p q k l x y) := (S.b^(2*l))^2

theorem extreme_shape (S : Encoding p q k l x y) (j : Fin 4)
    (hx : Regular k (S.pIndex j)) (hy : Regular l (S.qIndex j)) :
    |directions x y j|=|(S.extremeP*S.extremeQ).im| ∨
    |directions x y j|=|(S.extremeP*star S.extremeQ).im| := by
  rw [←S.fits j]
  rcases block_regular (z:=S.a) hx with ap|ap <;>
    rcases block_regular (z:=S.b) hy with bq|bq
  · left
    rw [offset,ap,bq,mul_pow]
    rfl
  · right
    rw [offset,ap,bq,mul_pow,←star_pow]
    rfl
  · right
    rw [offset,ap,bq,mul_pow,←star_pow]
    change |(star S.extremeP*S.extremeQ).im|=_
    rw [show star S.extremeP*S.extremeQ=star (S.extremeP*star S.extremeQ) by simp [star_mul,mul_comm]]
    simp only [Zsqrtd.im_star,abs_neg]
  · left
    rw [offset,ap,bq,mul_pow,←star_pow,←star_pow,←star_mul,Zsqrtd.im_star,abs_neg]
    rw [mul_comm]
    rfl

private theorem three_regular (S : Encoding p q k l x y) (o : Fin 4)
    (h : ∀ j≠o, Regular k (S.pIndex j) ∧ Regular l (S.qIndex j)) : False := by
  let i := retained o 0
  let j := retained o 1
  let k := retained o 2
  have ij : i≠j := by dsimp only [i,j]; fin_cases o <;> decide
  have ik : i≠k := by dsimp only [i,k]; fin_cases o <;> decide
  have jk : j≠k := by dsimp only [j,k]; fin_cases o <;> decide
  obtain ⟨iP,iQ⟩ := h i (retained_ne o 0)
  obtain ⟨jP,jQ⟩ := h j (retained_ne o 1)
  obtain ⟨kP,kQ⟩ := h k (retained_ne o 2)
  rcases extreme_shape S i iP iQ with A|A <;>
    rcases extreme_shape S j jP jQ with B|B <;>
    rcases extreme_shape S k kP kQ with C|C <;> first
      | exact ij (S.distinct (A.trans B.symm))
      | exact ik (S.distinct (A.trans C.symm))
      | exact jk (S.distinct (B.trans C.symm))

/-- The exceptions of both prime blocks exist and are at different cells. -/
theorem exceptions (S : Encoding p q k l x y) :
    ∃ i j, i≠j ∧ ¬Regular k (S.pIndex i) ∧ ¬Regular l (S.qIndex j) := by
  classical
  obtain ⟨i,A⟩ := regular_except S.pOne
  obtain ⟨j,B⟩ := regular_except S.qOne
  have iE : ¬Regular k (S.pIndex i) := by
    intro hi
    apply three_regular S j
    intro t tj
    by_cases e : t=i
    · exact ⟨e ▸ hi,B t tj⟩
    · exact ⟨A t e,B t tj⟩
  have jE : ¬Regular l (S.qIndex j) := by
    intro hj
    apply three_regular S i
    intro t ti
    by_cases e : t=j
    · exact ⟨A t ti,e ▸ hj⟩
    · exact ⟨A t ti,B t e⟩
  refine ⟨i,j,?_,iE,jE⟩
  intro eq
  subst j
  exact three_regular S i (fun t H => ⟨A t H,B t H⟩)

#print axioms first_height
#print axioms exceptions
end TwoPrimeCenter
