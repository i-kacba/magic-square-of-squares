import MagicSquareResearch.ThreePrimeCubedContentCertificate
import MagicSquareResearch.ThreeBlockBinarySquare
import MagicSquareResearch.FiveFactorPrimitivity

/-! Recover cubed-prime profiles from the four physical opposite pairs. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical MagicSquareCenter
open Physical.Binary.ThreeBlock

theorem recover_grid {e p q r : ℕ} (he : e=p^3*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) :
    ∃ (D : PrimeWords) (I : Indices), D.p=p ∧ D.q=q ∧ D.r=r ∧ InRange I ∧
      Represents (generators D) exponents I x y ∧
      (∀ i, AtMostOne (fun j => 0<I j i ∧ I j i<2*exponents i)) ∧
      ∃ j, I j 0=1 ∨ I j 0=2 ∨ I j 0=4 ∨ I j 0=5 := by
  have H : Powers e ![p,q,r] exponents := by
    refine ⟨?_,?_,by decide,?_⟩
    · intro i
      fin_cases i <;> assumption
    · intro i j eq
      fin_cases i <;> fin_cases j <;> simp_all
    · simpa [exponents] using he
  obtain ⟨a,I,N,bound,rep,j,i,lo,hi,mid⟩ := physical_intermediate H prim distinct sq
  have mod4 (i) := primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
  let D : PrimeWords := ⟨p,q,r,a 0,a 1,a 2,hp,hq,hr,pq,pr,qr,mod4 0,mod4 1,mod4 2,N 0,N 1,N 2⟩
  have gen : generators D=a := by
    funext j
    fin_cases j <;> rfl
  refine ⟨D,I,rfl,rfl,rfl,bound,gen.symm ▸ rep,fun i => single_interior H prim sq N rep i,j,?_⟩
  fin_cases i
  · change 0<I j 0 at lo
    change I j 0<6 at hi
    change I j 0≠3 at mid
    omega
  · change 0<I j 1 at lo
    change I j 1<2 at hi
    change I j 1≠1 at mid
    omega
  · change 0<I j 2 at lo
    change I j 2<2 at hi
    change I j 2≠1 at mid
    omega

theorem recover_square {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^3*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    ∃ (D : PrimeWords) (I : Indices), D.p=p ∧ D.q=q ∧ D.r=r ∧ InRange I ∧
      Fits (words D I) (g 0 0 - g 1 1) (g 0 2 - g 1 1) ∧
      (∀ i, AtMostOne (fun j => 0<I j i ∧ I j i<2*exponents i)) ∧
      ∃ j, I j 0=1 ∨ I j 0=2 ∨ I j 0=4 ∨ I j 0=5 := by
  have root : e=p^3*q^1*r^1 := by simpa only [pow_one] using he
  have prim := primitive_three_prime_powers_of_total_five lines distinct sq center root hp hq hr (by decide)
  have board := ((lines_iff g s).mp lines).2
  rw [center] at board
  obtain ⟨D,I,ep,eq,er,ran,rep,unique,mid⟩ :=
    recover_grid he hp hq hr pq pr qr (board ▸ prim) (board ▸ distinct) (board ▸ sq)
  exact ⟨D,I,ep,eq,er,ran,by rw [center]; exact fits_of_represents rep,unique,mid⟩

#print axioms recover_square
end ThreePrimeResidual.CubedContent
