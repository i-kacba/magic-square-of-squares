import MagicSquareResearch.MixedPhaseDenominatorObstruction
import MagicSquareResearch.CenterDistinctSupport

/-! A scale-free test on the denominators of the four physical displacements. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet GaussianWords

/-- The four reduced denominators in physical column order. -/
def offsetDens (e : ℕ) (a b : ℤ) (j : Fin 4) : ℕ :=
  (normalizedCorner e (directions a b j)).den

/-- On a centered board, the first two denominators already recover the
common denominator of all four rational displacements. -/
def cornerLCM (D : Fin 4 → ℕ) := (D 0).lcm (D 1)

def fourGCD (D : Fin 4 → ℕ) := ((D 0).gcd (D 1)).gcd ((D 2).gcd (D 3))

private theorem gcd_lcm_at_column {D : Fin 4 → ℕ} (pos : ∀ i, 0<D i)
    {p v k : ℕ} (vk : v≤k) (j : Fin 4)
    (one : (D j).factorization p=2*v) (others : ∀ l, l≠j → (D l).factorization p=2*k) :
    (fourGCD D).factorization p=2*v ∧ (cornerLCM D).factorization p=2*k := by
  have g01 := Nat.gcd_pos_of_pos_left (D 1) (pos 0)
  have g23 := Nat.gcd_pos_of_pos_left (D 3) (pos 2)
  have eval (i : Fin 4) : (D i).factorization p=if i=j then 2*v else 2*k := by
    split_ifs with h
    · exact h ▸ one
    · exact others i h
  dsimp only [fourGCD,cornerLCM]
  rw [Nat.factorization_gcd g01.ne' g23.ne',Nat.factorization_gcd (pos 0).ne' (pos 1).ne',
    Nat.factorization_gcd (pos 2).ne' (pos 3).ne',Nat.factorization_lcm (pos 0).ne' (pos 1).ne']
  simp only [Finsupp.inf_apply,Finsupp.sup_apply,eval]
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by fin_cases j <;> decide
  rcases cases with rfl|rfl|rfl|rfl <;> simp +decide <;> omega

/-- This number is computed from reduced denominators by integer gcd and division. -/
def denominatorOverlap (D : Fin 4 → ℕ) := (fourGCD D).gcd (cornerLCM D / fourGCD D)

private theorem overlap_at_column {D : Fin 4 → ℕ} (pos : ∀ i, 0<D i)
    {p v k : ℕ} (vk : v≤k) (j : Fin 4)
    (one : (D j).factorization p=2*v) (others : ∀ l, l≠j → (D l).factorization p=2*k) :
    (denominatorOverlap D).factorization p=2*min v (k-v) := by
  let G := fourGCD D
  let L := cornerLCM D
  have gp : 0<G := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (pos 0))
  have lp : L≠0 := Nat.lcm_ne_zero (pos 0).ne' (pos 1).ne'
  have gl : G∣L := ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)).trans (Nat.dvd_lcm_left ..)
  have qpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero lp) gl) gp
  obtain ⟨gval,lval⟩ := gcd_lcm_at_column pos vk j one others
  change (G.gcd (L/G)).factorization p=_
  rw [Nat.factorization_gcd gp.ne' qpos.ne',Finsupp.inf_apply,Nat.factorization_div gl,Finsupp.tsub_apply]
  change min ((fourGCD D).factorization p) ((cornerLCM D).factorization p-(fourGCD D).factorization p)=_
  rw [gval,lval]
  omega

private theorem gcd_overlap_of_drop {D : Fin 4 → ℕ} (pos : ∀ i, 0<D i)
    {p v k : ℕ} (prime : p.Prime) (vp : 0<v) (vk : v<k) (j : Fin 4)
    (one : (D j).factorization p=2*v) (others : ∀ l, l≠j → (D l).factorization p=2*k) :
    p^2 ∣ denominatorOverlap D := by
  have gp : 0<fourGCD D := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (pos 0))
  have onz : 0<denominatorOverlap D := Nat.gcd_pos_of_pos_left _ gp
  apply (prime.pow_dvd_iff_le_factorization onz.ne').mpr
  rw [overlap_at_column pos vk.le j one others]
  omega

/-- At each prime of a primitive center, the gcd records the distance of its
one exceptional Gaussian index from the nearest endpoint or midpoint. -/
theorem physical_overlap_at_prime {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (i : e.primeFactors) :
    ∃ j : Fin 4, let k := e.factorization i
                 let v := ((idx i j:ℤ)-(k:ℤ)).natAbs
                 (denominatorOverlap (offsetDens e a b)).factorization i=2*min v (k-v) ∧
                   ∀ l, l≠j → idx i l=0 ∨ idx i l=2*k := by
  let k := e.factorization i
  have kp := BinaryDepthPhase.depth_pos he i
  obtain ⟨j,J⟩ := (row_extremal he prim sq π idx norm bound fit i).2
  have extremal (l) (ne : l≠j) : idx i l=0 ∨ idx i l=2*k := by
    have H := J l ne
    change |((idx i l : ℚ)-k)/(k:ℚ)|=1 at H
    have kpos : (0:ℚ)<k := by exact_mod_cast kp
    rw [abs_div,abs_of_pos kpos,div_eq_iff kpos.ne',one_mul,abs_eq (le_of_lt kpos)] at H
    rcases H with h|h
    · right
      exact_mod_cast (show (idx i l:ℚ)=2*(k:ℚ) by linarith)
    · left
      exact_mod_cast (show (idx i l:ℚ)=0 by linarith)
  have den (l) := (OffsetDenominator.physical_offset_valuations he prim sq π idx norm bound fit i l).1
  let v := ((idx i j:ℤ)-(k:ℤ)).natAbs
  have bd := bound i j
  change idx i j≤2*k at bd
  refine ⟨j,overlap_at_column (D:=offsetDens e a b) (fun _ => Rat.den_pos _) (show v≤k by dsimp [v]; omega) j (den j) ?_,extremal⟩
  intro l ne
  change (normalizedCorner e (directions a b l)).den.factorization i=2*k
  rw [den]
  change 2*((idx i l:ℤ)-(k:ℤ)).natAbs=2*k
  rcases extremal l ne with h|h <;> rw [h] <;> omega

/-- Any nontrivial relation on any scale puts the square of a split prime
in the gcd of the common part of the four denominators and its complement. -/
theorem phase_relation_denominator_gcd {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    {n : Fin 4 → ℤ} (ne : n≠0) (rel : (∏ j, gaussPhase (w j)^n j)^4=1) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    ∃ p : ℕ, p.Prime ∧ p%4=1 ∧ p^2 ∣ denominatorOverlap D := by
  intro D
  obtain ⟨p,j,v,k,hp,sp,vp,vk,one,others⟩ :=
    phase_relation_denominator_drop lines center distinct sq w wn fit ne rel
  exact ⟨p,hp,sp,gcd_overlap_of_drop (D:=D) (fun _ => Rat.den_pos _) hp vp vk j one others⟩

/-- No words, phase relation, rank or primitivity are supplied by the caller.
Any additional center primes in the common scale disappear from the test. -/
theorem three_split_primes_denominator_gcd {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (three : (splitPrimeFactors e).toFinset.card≤3 ∨
      (cornerLCM (offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1))).primeFactors.card≤3) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    ∃ p : ℕ, p.Prime ∧ p%4=1 ∧ p^2 ∣ denominatorOverlap D := by
  intro D
  obtain ⟨he,normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,k,u,v,root,dp,inj,square,prim,scale⟩ :=
    primitive_grid_factor he (by rw [←normal]; exact distinct) (by rw [←normal]; exact sq)
  let A := g 0 0-g 1 1
  let B := g 0 2-g 1 1
  have sc := scale 1 1
  have s0 := scale 0 0
  have s2 := scale 0 2
  change (e:ℤ)^2=(k:ℤ)^2*(d:ℤ)^2 at sc
  change (e:ℤ)^2+A=(k:ℤ)^2*((d:ℤ)^2+u) at s0
  change (e:ℤ)^2+B=(k:ℤ)^2*((d:ℤ)^2+v) at s2
  have au : A=(k:ℤ)^2*u := by linear_combination s0-sc
  have bv : B=(k:ℤ)^2*v := by linear_combination s2-sc
  have kq : (k:ℚ)≠0 := by exact_mod_cast (show k≠0 by intro z; simp [root,z] at he)
  have equal : D=offsetDens d u v := by
    funext l
    change (normalizedCorner e (directions A B l)).den=_
    have h : directions A B l=(k:ℤ)^2*directions u v l := by
      fin_cases l <;> simp [directions,au,bv] <;> ring
    apply congrArg Rat.den
    dsimp only [normalizedCorner]
    rw [h,root]
    push_cast
    rw [mul_pow,mul_comm ((d:ℚ)^2),mul_div_mul_left _ _ (pow_ne_zero 2 kq)]
  have card : d.primeFactors.card≤3 := by
    rcases three with support|small
    · exact (Finset.card_le_card (split_support_of_primitive he (root ▸ dvd_mul_right d k)
        (show PrimitiveCenter d from ⟨u,v,dp,inj,square,prim⟩))).trans support
    · have lcm_eq : cornerLCM (offsetDens d u v)=d^2 := (center_sq_eq_lcm_den dp prim).symm
      change (cornerLCM D).primeFactors.card≤3 at small
      rwa [equal,lcm_eq,Nat.primeFactors_pow d (by decide : 2≠0)] at small
  obtain ⟨π,idx,norm,bound,fit⟩ := physical_words dp prim square
  have low : (valuationMatrix d idx).rank≤3 := (valuationMatrix d idx).rank_le_card_height.trans
    (by simpa only [Fintype.card_coe] using card)
  obtain ⟨p,j,t,m,hp,sp,tp,tm,one,others⟩ :=
    rank_three_denominator_drop dp prim inj square π idx norm bound fit low
  rw [equal]
  exact ⟨p,hp,sp,gcd_overlap_of_drop (D:=offsetDens d u v) (fun _ => Rat.den_pos _) hp tp tm j one others⟩

#print axioms physical_overlap_at_prime
#print axioms phase_relation_denominator_gcd
#print axioms three_split_primes_denominator_gcd
end MagicSquareCenter.PhaseRelations
