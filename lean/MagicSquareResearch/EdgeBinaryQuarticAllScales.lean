import MagicSquareResearch.EdgeBinaryQuarticFourClasses
import MagicSquareResearch.SquareSignedSubsetsCore

/-! The four physical sign classes for either normalized edge at every scale. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual

def edgeIndex (difference : Bool) : Fin 4 := if difference then 3 else 2
def edgeLeft (negative : Bool) (a : ℤ) := if negative then -a else a
def edgeRight (difference negative : Bool) (b : ℤ) :=
  edgeLeft negative (if difference then -b else b)

def edgeWords (difference negative : Bool) (w : Fin 4 → G) : Fin 4 → G :=
  let v : Fin 4 → G := if difference then ![w 0,star (w 1),w 3,w 2] else w
  if negative then fun j => star (v j) else v

private theorem grid_transpose (m a b : ℤ) (i j : Fin 3) :
    grid m a (-b) i j=grid m a b j i := by
  fin_cases i <;> fin_cases j <;> simp [grid] <;> ring

private theorem grid_reverse (m a b : ℤ) (i j : Fin 3) :
    grid m (-a) (-b) i j=grid m a b i.rev j.rev := by
  fin_cases i <;> fin_cases j <;> simp [grid,Fin.rev] <;> ring

private theorem symmetry_grid {m a b : ℤ} (inj : (grid m a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid m a b i j)) (d n : Bool) :
    (grid m (edgeLeft n a) (edgeRight d n b)).Injective2 ∧
     ∀ i j, PositiveSquare (grid m (edgeLeft n a) (edgeRight d n b) i j) := by
  let c := if d then -b else b
  have B : (grid m a c).Injective2 ∧ ∀ i j, PositiveSquare (grid m a c i j) := by
    cases d
    · exact ⟨inj,sq⟩
    · refine ⟨?_,?_⟩
      · intro i j k l e
        change grid m a (-b) i k=grid m a (-b) j l at e
        rw [grid_transpose,grid_transpose] at e
        exact ⟨(inj e).2,(inj e).1⟩
      · intro i j
        change PositiveSquare (grid m a (-b) i j)
        rw [grid_transpose]
        exact sq j i
  cases n
  · exact B
  · change (grid m (-a) (-c)).Injective2 ∧ ∀ i j, PositiveSquare (grid m (-a) (-c) i j)
    refine ⟨?_,?_⟩
    · intro i j k l e
      rw [grid_reverse,grid_reverse] at e
      exact ⟨Fin.rev_injective (B.1 e).1,Fin.rev_injective (B.1 e).2⟩
    · intro i j
      rw [grid_reverse]
      exact B.2 _ _

private theorem signed_words_symmetry {e : ℕ} {a b : ℤ} {W : Fin 4 → G}
    (N : ∀ j, (W j).norm.natAbs=e^2) (O : ∀ j, offset (W j)=directions a b j)
    (d n : Bool) :
    (∀ j, (edgeWords d n W j).norm.natAbs=e^2) ∧
      (∀ j, offset (edgeWords d n W j)=directions (edgeLeft n a) (edgeRight d n b) j) := by
  have os (z : G) : offset (star z)= -offset z := by rw [offset,←star_pow,Zsqrtd.im_star]; rfl
  constructor
  · intro j
    cases d <;> cases n <;> fin_cases j <;> simp [edgeWords,N]
  · intro j
    cases d <;> cases n <;> fin_cases j <;>
      simp [edgeWords,edgeLeft,edgeRight,os,O,directions] <;> ring

private theorem normalized_at_positive_edge (e : ℕ) (a b : ℤ) (d n : Bool) :
    normalizedCorner e (edgeLeft n a+edgeRight d n b) =
      if n then -normalizedCorner e (directions a b (edgeIndex d))
      else normalizedCorner e (directions a b (edgeIndex d)) := by
  cases d <;> cases n <;> simp [normalizedCorner,edgeLeft,edgeRight,edgeIndex,directions] <;> ring

private theorem scaled_word_from_phase {e d k : ℕ} (he : 0<e) (dp : 0<d) (root : e=k*d)
    {w z : G} (wn : w.norm.natAbs=e^2) (zn : z.norm.natAbs=d^2)
    (phase : gaussPhase w=gaussPhase z) :
    ∃ v : G, w=(k:G)*v ∧ v.norm.natAbs=d^2 := by
  rw [gaussPhase_eq_normalized_square he wn,gaussPhase_eq_normalized_square dp zn] at phase
  have d0 : (d:ℂ)≠0 := by exact_mod_cast dp.ne'
  have e0 : (e:ℂ)≠0 := by exact_mod_cast he.ne'
  have C : (e:ℂ)=(k:ℂ)*(d:ℂ) := by exact_mod_cast root
  have cancel (t : G) (eq : (w:ℂ)/(e:ℂ)=(t:ℂ)/(d:ℂ)) : w=(k:G)*t := by
    apply GaussianInt.toComplex_injective
    have H := (div_eq_div_iff e0 d0).mp eq
    rw [C] at H
    have out : (w:ℂ)=(k:ℂ)*(t:ℂ) := by
      apply mul_right_cancel₀ d0
      linear_combination H
    simpa using out
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp phase with E|E
  · exact ⟨z,cancel z E,zn⟩
  · exact ⟨-z,cancel (-z) (by simpa only [map_neg,neg_div] using E),
      by simpa only [Zsqrtd.norm_neg] using zn⟩

private theorem scaled_offset (k : ℕ) (z : G) :
    offset ((k:G)*z)=(k:ℤ)^2*offset z := by
  rw [offset,mul_pow,←Nat.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_natCast,
    Zsqrtd.im_natCast,zero_mul,add_zero,Nat.cast_pow]
  rfl

/-- The factorization retains the original words, after the displayed
square symmetry and extraction of their common rational scale. -/
structure ScaleClassFactorization (e : ℕ) (a b : ℤ) (d : Bool) (W : Fin 4 → G) where
  negative : Bool
  scale : ℕ
  f : ℕ
  fp : 0<f
  A : ℤ
  B : ℤ
  root : e = scale*(5*f)
  scale_pos : 0<scale
  grid_scale : ∀ i j, grid ((e:ℤ)^2) (edgeLeft negative a) (edgeRight d negative b) i j =
    (scale:ℤ)^2*grid (((5*f:ℕ):ℤ)^2) A B i j
  edge : A+B=24*(f:ℤ)^2
  primitive : Primitive (grid (((5*f:ℕ):ℤ)^2) A B)
  distinct : (grid (((5*f:ℕ):ℤ)^2) A B).Injective2
  square : ∀ i j, PositiveSquare (grid (((5*f:ℕ):ℤ)^2) A B i j)
  words : Fin 4 → G
  units : Fin 4 → G
  generators : (5*f).primeFactors → G
  idx : (5*f).primeFactors → Fin 4 → ℕ
  word_scale : ∀ j, edgeWords d negative W j=(scale:G)*words j
  norm : ∀ j, normZ (words j)=((5*f:ℕ):ℤ)^2
  offset : ∀ j, ThreePrimeResidual.offset (words j)=directions A B j
  generator_norm : ∀ i, normZ (generators i)=(i:ℕ)
  bound : ∀ i j, idx i j ≤ 2*(5*f).factorization i
  factor : ∀ j, (units j).norm.natAbs=1 ∧
    words j=units j*columnWords generators (fun i => (5*f).factorization i) idx j
  five_depth : (5*f).factorization 5=1
  blocks :
    let he : 0<5*f := Nat.mul_pos (by decide) fp
    let fe : f∣5*f := dvd_mul_left _ _
    let label := endpointClass he fe idx 3
    let F := signBlock label
    Function.Surjective label ∧
    (∀ i : f.primeFactors, let p := liftPrime he fe i
      (5*f).factorization p=f.factorization i ∧
      e.factorization i=scale.factorization i+f.factorization i ∧
      idx p 2=(5*f).factorization p ∧
      ∀ j, j≠2 → idx p j=0 ∨ idx p j=2*(5*f).factorization p) ∧
    (∏ t, F t)=f ∧ Pairwise (fun i j => (F i).Coprime (F j)) ∧
    ∀ s, 1 < F s ∧ (F s)^4 < 75*f^2

set_option maxHeartbeats 600000 in
/-- Every originally signed family of physical words admits one
decomposition carrying all four classes at the primitive height. -/
theorem four_classes_all_scales {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (d : Bool) (fixed : |normalizedCorner e (directions a b (edgeIndex d))|=24/25)
    (W : Fin 4 → G)
    (wn : ∀ j, (W j).norm.natAbs=e^2) (wo : ∀ j, offset (W j)=directions a b j) :
    Nonempty (ScaleClassFactorization e a b d W) := by
  classical
  let target := normalizedCorner e (directions a b (edgeIndex d))
  have negChoice : ∃ n : Bool, (if n then -target else target)=24/25 := by
    rcases (abs_eq (by norm_num : (0:ℚ)≤24/25)).mp fixed with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,by change -target=24/25; rw [show target= -(24/25) from h]; ring⟩
  obtain ⟨n,nt⟩ := negChoice
  let A₀ := edgeLeft n a
  let B₀ := edgeRight d n b
  let V := edgeWords d n W
  obtain ⟨inj₀,sq₀⟩ := symmetry_grid inj sq d n
  obtain ⟨vn,vo⟩ := signed_words_symmetry wn wo d n
  have edge₀ : normalizedCorner e (A₀+B₀)=24/25 := (normalized_at_positive_edge e a b d n).trans nt
  obtain ⟨e',k,A,B,z,root,ep,prim,distinct,square,zn,zf,scales,phase⟩ :=
    AllScalesPhase.primitive_words he inj₀ sq₀ V vn (fun j => congrArg abs (vo j))
  have kp : 0<k := Nat.pos_of_ne_zero (fun eq => by rw [root,eq,zero_mul] at he; exact Nat.lt_irrefl _ he)
  have kq : (k:ℚ)≠0 := by exact_mod_cast kp.ne'
  have E' : normalizedCorner e' (A+B)=24/25 := by
    have h := scales 2
    change A₀+B₀=(k:ℤ)^2*(A+B) at h
    rw [normalizedCorner,h,root] at edge₀
    push_cast at edge₀
    rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 kq)] at edge₀
    simpa [normalizedCorner] using edge₀
  have absE : |normalizedCorner e' (directions A B 2)|=24/25 := by
    change |normalizedCorner e' (A+B)|=24/25
    rw [E',abs_of_pos (by norm_num)]
  obtain ⟨f,ef,no5,_⟩ := EdgeBinaryDenominator.primitive_24_25_shape ep prim distinct square
    (Or.inl rfl) absE
  subst e'
  have fp : 0<f := by omega
  have e5 : (5*f).factorization 5=1 := by
    rw [Nat.factorization_mul (by decide) fp.ne',Finsupp.add_apply,Nat.prime_five.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd no5,add_zero]
  have edge : A+B=24*(f:ℤ)^2 := by
    have E := EdgePole.scaled_edge fp (A+B)
    rw [E'] at E
    have H : normalizedCorner f (A+B)=24 := by rw [←E]; norm_num
    exact_mod_cast (div_eq_iff (by positivity : (f:ℚ)^2≠0)).mp H
  choose w Wscale wN using fun j => scaled_word_from_phase he ep root (vn j) (zn j) (phase j)
  have wO (j) : offset (w j)=directions A B j := by
    have h := (vo j).trans (scales j)
    rw [Wscale j,scaled_offset] at h
    exact mul_left_cancel₀ (show (k:ℤ)^2≠0 by positivity) h
  have normw (j) : normZ (w j)=((5*f:ℕ):ℤ)^2 := by
    have N := congrArg (fun x : ℕ => (x:ℤ)) (wN j)
    rwa [GaussianInt.abs_natCast_norm,←normZ_eq,Nat.cast_pow] at N
  obtain ⟨π,idx,u,N,Bd,U,Fs,_,_⟩ :=
    physical_word_phase_relations ep prim distinct square w wN (fun j => congrArg abs (wO j))
  have factors (j) := And.intro (U j) (Fs j)
  obtain ⟨surj,ends,prod,cop,cap⟩ :=
    primitive_four_sign_classes fp edge prim distinct square w u π idx normw wO N Bd factors
  have gscale (i j : Fin 3) :
      grid ((e:ℤ)^2) A₀ B₀ i j=(k:ℤ)^2*grid (((5*f:ℕ):ℤ)^2) A B i j := by
    have ax := scales 0
    have bx := scales 1
    change A₀=(k:ℤ)^2*A at ax
    change B₀=(k:ℤ)^2*B at bx
    rw [root,ax,bx]
    push_cast
    fin_cases i <;> fin_cases j <;> simp [grid] <;> ring
  refine ⟨⟨n,k,f,fp,A,B,root,kp,gscale,edge,prim,distinct,square,w,u,π,idx,
    Wscale,normw,wO,N,Bd,factors,e5,surj,?_,prod,cop,cap⟩⟩
  intro i
  have ip := (Nat.mem_primeFactors.mp i.property).1
  have idv := (Nat.mem_primeFactors.mp i.property).2.1
  have np : ¬ (i:ℕ)∣5 := fun d =>
    no5 (((Nat.prime_dvd_prime_iff_eq ip Nat.prime_five).mp d) ▸ idv)
  have dep : (5*f).factorization (i:ℕ)=f.factorization i := by
    rw [Nat.factorization_mul (by decide) fp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd np,zero_add]
  have all : e.factorization i=k.factorization i+f.factorization i := by
    rw [root,Nat.factorization_mul kp.ne' ep.ne',Finsupp.add_apply,dep]
  exact ⟨dep,all,(ends i).1,(ends i).2⟩

/-- Every positive distinct square grid with the specified edge has a
single original word family carrying the four-class decomposition. -/
theorem exists_four_classes_all_scales {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (d : Bool) (fixed : |normalizedCorner e (directions a b (edgeIndex d))|=24/25) :
    ∃ W : Fin 4 → G, (∀ j, (W j).norm.natAbs=e^2) ∧
      (∀ j, offset (W j)=directions a b j) ∧ Nonempty (ScaleClassFactorization e a b d W) := by
  obtain ⟨W,N,O⟩ := SquareSignedSubsets.exact_grid_words sq
  exact ⟨W,N,O,four_classes_all_scales he inj sq d fixed W N O⟩


/-- The same result in the original eight-line grid coordinates. -/
theorem original_grid_four_classes {g : Fin 3 → Fin 3 → ℤ} {lineSum : ℤ} {e : ℕ}
    (lines : Lines g lineSum) (center : g 1 1=(e:ℤ)^2) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) (d : Bool) :
    let a := g 0 0-g 1 1
    let b := g 0 2-g 1 1
    |normalizedCorner e (directions a b (edgeIndex d))|=24/25 →
    ∃ W : Fin 4 → G, (∀ j, (W j).norm.natAbs=e^2) ∧
      (∀ j, offset (W j)=directions a b j) ∧ Nonempty (ScaleClassFactorization e a b d W) := by
  intro a b fixed
  obtain ⟨he,hg⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  change g=grid ((e:ℤ)^2) a b at hg
  exact exists_four_classes_all_scales he (hg ▸ inj) (hg ▸ sq) d fixed

#print axioms original_grid_four_classes

#print axioms four_classes_all_scales
#print axioms exists_four_classes_all_scales

end MagicSquareCenter.EdgeBinaryQuartic
