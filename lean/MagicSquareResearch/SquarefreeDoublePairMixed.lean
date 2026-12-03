import MagicSquareResearch.SquarefreeDoublePairPhysical
import MagicSquareResearch.WitnessDescent

/-! A balanced prime at the doubled corner removes the mixed slope branch. -/
namespace MagicSquareCenter.SquarefreeDoublePair
open ThreePrimeResidual ThreePrimeResidual.Physical GlobalQuartet
open PhaseRelations (columnWords)
open MagicSquareCenter.GaussianWords (weight valuationMatrix)

/-- The four mixed placements all require the quartic square branch,
with the high-pair circle retained for the same rational point. -/
def PositiveMixedTest (a b : ℚ) : Prop :=
  ∃ P : PairData a (a+b) b (a-b),
    P.s=2*P.r^2-1 ∧ IsSquare (4*P.r^4-12*P.r^3-15*P.r^2+12*P.r+12)

/-- If a center prime divides the doubled corner and is coprime to the other
one, the exact mixed slope is incompatible with the high-pair circle. -/
theorem mixed_positive_of_balanced {p e : ℕ} (hp : p.Prime) (po : p≠2) (he : 0<e)
    (pe : p∣e) {a b : ℤ} (pa : (p:ℤ)∣a) (pb : ¬(p:ℤ)∣b)
    (T : MixedTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2)) :
    PositiveMixedTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) := by
  obtain ⟨P,test⟩ := T
  rcases test with test|⟨_,slope⟩
  · exact ⟨P,test⟩
  let r := P.r
  have high : ((a:ℚ)/(e:ℚ)^2)^2+2*r*((a:ℚ)/(e:ℚ)^2)*
      ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)+
      ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)^2=P.t^2 := P.high
  let _ : Fact p.Prime := ⟨hp⟩
  let N := (e:ℤ)^2
  let n := r.num
  let d : ℤ := r.den
  have RN : (n:ℚ)/(d:ℚ)=r := by simpa [n,d] using r.num_div_den
  have en : (N:ℚ)≠0 := by
    have q : (e:ℚ)≠0 := by exact_mod_cast he.ne'
    simpa [N] using pow_ne_zero 2 q
  have dn : (d:ℚ)≠0 := by
    dsimp [d]
    exact_mod_cast r.den_ne_zero
  have high' : ((a:ℚ)/(N:ℚ))^2+2*r*((a:ℚ)/(N:ℚ))*(((a+b:ℤ):ℚ)/(N:ℚ))
      +(((a+b:ℤ):ℚ)/(N:ℚ))^2+r^2=1 := by
    have C : r^2+P.t^2=1 := P.circle
    simpa only [N,Int.cast_pow,Int.cast_natCast,Int.cast_add,add_div] using
      (show ((a:ℚ)/(e:ℚ)^2)^2+2*r*((a:ℚ)/(e:ℚ)^2)*
          ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)+
          ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)^2+r^2=1 by linear_combination high+C)
  have E : (a^2+(a+b)^2)*d^2+2*n*a*(a+b)*d+n^2*N^2=d^2*N^2 := by
    rw [←RN] at high'
    field_simp [en,dn] at high'
    exact_mod_cast (show ((a:ℚ)^2+(((a+b:ℤ):ℚ))^2)*(d:ℚ)^2+
      2*(n:ℚ)*(a:ℚ)*(((a+b:ℤ):ℚ))*(d:ℚ)+(n:ℚ)^2*(N:ℚ)^2=(d:ℚ)^2*(N:ℚ)^2 by
      linear_combination high')
  have pA : (a:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr pa
  have pB : (b:ZMod p)≠0 := fun h => pb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  have pN : (N:ZMod p)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr
    exact (show (p:ℤ)∣(e:ℤ) by exact_mod_cast pe).trans (dvd_pow_self _ (by decide : 2≠0))
  have pD : (d:ZMod p)=0 := by
    have H := congrArg (Int.castRingHom (ZMod p)) E
    have h : (b:ZMod p)^2*(d:ZMod p)^2=0 := by simpa [pA,pN] using H
    by_contra D
    exact (mul_ne_zero (pow_ne_zero _ pB) (pow_ne_zero _ D)) h
  have pn : (n:ZMod p)≠0 := by
    intro H
    have D := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp pD
    have U := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp H
    have G : p∣r.num.natAbs.gcd r.den :=
      Nat.dvd_gcd (Int.natCast_dvd.mp U) (by
        dsimp [d] at D
        exact_mod_cast D)
    exact hp.ne_one (Nat.dvd_one.mp (r.reduced.gcd_eq_one ▸ G))
  have pTwo : (2:ZMod p)≠0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact po ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one)
  change (1-8*r^2*(1+r))*((a:ℚ)/(e:ℚ)^2)=4*r^2*(2*r+3)*((b:ℚ)/(e:ℚ)^2) at slope
  have e0 : (e:ℚ)^2≠0 := by simpa [N] using en
  rw [←mul_div_assoc,←mul_div_assoc,div_left_inj' e0,←RN] at slope
  field_simp [dn] at slope
  have F : (d^3-8*n^2*(d+n))*a=4*n^2*(2*n+3*d)*b := by
    exact_mod_cast (show ((d:ℚ)^3-8*(n:ℚ)^2*((d:ℚ)+(n:ℚ)))*(a:ℚ)=
      4*(n:ℚ)^2*(2*(n:ℚ)+3*(d:ℚ))*(b:ℚ) by linear_combination slope)
  have H := congrArg (Int.castRingHom (ZMod p)) F
  have h : (0:ZMod p)=4*(n:ZMod p)^2*(2*(n:ZMod p))*(b:ZMod p) := by
    simpa [pA,pD] using H
  have pFour : (4:ZMod p)≠0 := by simpa only [show (4:ZMod p)=2*2 by ring] using mul_ne_zero pTwo pTwo
  exact False.elim ((mul_ne_zero (mul_ne_zero (mul_ne_zero pFour (pow_ne_zero _ pn))
    (mul_ne_zero pTwo pn)) pB) h.symm)

#print axioms mixed_positive_of_balanced
/-- Each doubled column has an odd center prime balanced in that column.
Its square divides that offset, while the prime divides none of the other
three offsets. -/
theorem balanced_prime_of_doubled {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (rows : ∀ t : Fin 4, ∃ i : e.primeFactors,
      (fun j => weight (e.factorization i) (idx i j))=rowVector σ sg t ∨
      (fun j => weight (e.factorization i) (idx i j))= -(rowVector σ sg t))
    (j : Fin 4) (dbl : 2 ≤ (σ j).val) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣e ∧ (p:ℤ)^2∣directions a b j ∧
      ∀ k : Fin 4, k≠j → ¬(p:ℤ)∣directions a b k := by
  classical
  have bal : ∃ t : Fin 4, pattern (σ j) t=1 := by
    generalize h : σ j = l at dbl ⊢
    fin_cases l
    · norm_num at dbl
    · norm_num at dbl
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  obtain ⟨t,P⟩ := bal
  have R : rowVector σ sg t j=0 := by
    unfold rowVector
    rw [P]
    cases sg j <;> decide +kernel
  obtain ⟨i,S⟩ := rows t
  have Z : weight (e.factorization i) (idx i j)=0 := by
    rcases S with S|S
    · exact (congrFun S j).trans R
    · simpa only [Pi.neg_apply,R,neg_zero] using congrFun S j
  have balanced : idx i j=e.factorization i := by
    unfold weight at Z
    rcases div_eq_zero_iff.mp Z with E|E
    · exact_mod_cast sub_eq_zero.mp E
    · have hp := Nat.mem_primeFactors.mp i.property
      exact False.elim ((hp.1.factorization_pos_of_dvd hp.2.2 hp.2.1).ne'
        (by exact_mod_cast E))
  obtain ⟨hp,dvd,ne⟩ := Nat.mem_primeFactors.mp i.property
  have pos := hp.factorization_pos_of_dvd ne dvd
  have nreg : ¬TwoPrimeCenter.Regular (e.factorization i) (idx i j) := by
    rw [balanced]
    unfold TwoPrimeCenter.Regular
    omega
  have D := TwoPrimeCenter.block_exception (norm i) (bound i j) nreg
  have W := D.trans (Finset.dvd_prod_of_mem
    (fun l : e.primeFactors => TwoPrimeCenter.block (π l) (e.factorization l) (idx l j))
    (Finset.mem_univ i))
  have O := FullPrime.rational_square_divides_offset W
  have dj : ((i:ℕ):ℤ)^2∣directions a b j := by
    rcases abs_eq_abs.mp (fit j) with E|E
    · exact E ▸ O
    · exact dvd_neg.mp (E ▸ O)
  have modFour := primitive_center_prime_mod_four hp dvd prim sq
  refine ⟨i,hp,by omega,dvd,dj,?_⟩
  intro k kj dk
  exact MagicSquares.Witness.no_two_directions hp (by omega) kj (primitive_center_prime_not_dvd_both_offsets prim hp dvd)
    ⟨dk,(dvd_pow_self _ (by decide : 2≠0)).trans dj⟩

def BalancedLayoutTest (a b : ℚ) (i j : Fin 4) : Prop :=
  match (min i.val j.val,max i.val j.val) with
  | (0,2) => PositiveMixedTest a b
  | (0,3) => PositiveMixedTest a (-b)
  | (1,2) => PositiveMixedTest b a
  | (1,3) => PositiveMixedTest b (-a)
  | _ => LayoutTest a b i j

private theorem strengthen_layout {e : ℕ} {a b : ℤ} (he : 0<e) {i j : Fin 4}
    (prime : ∀ k : Fin 4, k=i ∨ k=j → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣e ∧
      (p:ℤ)^2∣directions a b k ∧ ∀ l : Fin 4, l≠k → ¬(p:ℤ)∣directions a b l)
    (T : LayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j) :
    BalancedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j := by
  let x := (a:ℚ)/(e:ℚ)^2
  let y := (b:ℚ)/(e:ℚ)^2
  have aTest (H : (0:Fin 4)=i ∨ (0:Fin 4)=j) (s : Bool) :
      MixedTest x (if s then y else -y) → PositiveMixedTest x (if s then y else -y) := by
    obtain ⟨p,hp,po,pe,P,N⟩ := prime 0 H
    have pa : (p:ℤ)∣a := (dvd_pow_self _ (by decide : 2≠0)).trans P
    have pb : ¬(p:ℤ)∣b := N 1 (by decide)
    cases s
    · simpa only [Bool.false_eq_true,if_false,x,y,Int.cast_neg,neg_div] using
        (mixed_positive_of_balanced hp po he pe pa (fun h => pb (dvd_neg.mp h)) (b:= -b))
    · simpa [x,y] using (mixed_positive_of_balanced hp po he pe pa pb)
  have bTest (H : (1:Fin 4)=i ∨ (1:Fin 4)=j) (s : Bool) :
      MixedTest y (if s then x else -x) → PositiveMixedTest y (if s then x else -x) := by
    obtain ⟨p,hp,po,pe,P,N⟩ := prime 1 H
    have pb : (p:ℤ)∣b := (dvd_pow_self _ (by decide : 2≠0)).trans P
    have pa : ¬(p:ℤ)∣a := N 0 (by decide)
    cases s
    · simpa only [Bool.false_eq_true,if_false,x,y,Int.cast_neg,neg_div] using
        (mixed_positive_of_balanced hp po he pe pb (fun h => pa (dvd_neg.mp h)) (b:= -a))
    · simpa [x,y] using (mixed_positive_of_balanced hp po he pe pb pa)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact T
    | exact aTest (by decide) true T
    | exact aTest (by decide) false T
    | exact bTest (by decide) true T
    | exact bTest (by decide) false T

/-- The squarefree rank-three residue supplies all four rows, an exclusive
balanced prime for each doubled direction, and the sharpened layout test. -/
theorem residual_balanced_layout {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) :
    (valuationMatrix e idx).rank=3 ∧ ∃ σ sg,
      coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ t : Fin 4, ∃ i : e.primeFactors,
        (fun j => weight (e.factorization i) (idx i j))=rowVector σ sg t ∨
        (fun j => weight (e.factorization i) (idx i j))= -(rowVector σ sg t)) ∧
      (∀ k : Fin 4, 2 ≤ (σ k).val → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣e ∧
        (p:ℤ)^2∣directions a b k ∧ ∀ l : Fin 4, l≠k → ¬(p:ℤ)∣directions a b l) ∧
      BalancedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) (σ.symm 2) (σ.symm 3) := by
  obtain ⟨R,σ,sg,K,rows,T⟩ := residual_profile_test he sf prim distinct sq π idx norm bound fit rank
  have P := balanced_prime_of_doubled prim sq π idx norm bound fit σ sg rows
  refine ⟨R,σ,sg,K,rows,P,strengthen_layout he (fun k H => P k ?_) T⟩
  rcases H with E|E <;> rw [E,σ.apply_symm_apply] <;> decide

#print axioms balanced_prime_of_doubled
#print axioms residual_balanced_layout
end MagicSquareCenter.SquarefreeDoublePair
