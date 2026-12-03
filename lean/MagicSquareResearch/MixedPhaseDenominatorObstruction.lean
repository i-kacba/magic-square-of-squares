import MagicSquareResearch.MixedGenusTwoComplete
import MagicSquareResearch.CenterOffsetDenominator

/-! A scale-invariant prime-valuation obstruction read from the four rational offsets. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet GaussianWords OffsetDenominator

/-- At rank below four, one reduced denominator strictly drops at a split prime
and still contains that prime. The other three have the same larger valuation. -/
theorem rank_three_denominator_drop {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (low : (valuationMatrix e idx).rank≤3) :
    ∃ (p : ℕ) (j : Fin 4) (v k : ℕ), p.Prime ∧ p%4=1 ∧ 0<v ∧ v<k ∧
      (normalizedCorner e (directions a b j)).den.factorization p=2*v ∧
      ∀ l, l≠j → (normalizedCorner e (directions a b l)).den.factorization p=2*k := by
  have nb : ¬BinaryDepthPhase.BinaryIndices e idx := by
    intro binary
    have H := rank_four_of_binary_indices he prim inj sq π idx norm bound fit binary
    omega
  unfold BinaryDepthPhase.BinaryIndices at nb
  push Not at nb
  obtain ⟨i,j,h0,hk,h2⟩ := nb
  let k := e.factorization i
  let D := fun l => (normalizedCorner e (directions a b l)).den.factorization i
  let v := ((idx i j:ℤ)-(k:ℤ)).natAbs
  have K : 0<k := BinaryDepthPhase.depth_pos he i
  have J := bound i j
  change idx i j≠k at hk
  change idx i j≠2*k at h2
  change idx i j≤2*k at J
  have small : 0<v ∧ v<k := by dsimp [v]; omega
  have den : D j=2*v := (physical_offset_valuations he prim sq π idx norm bound fit i j).1
  have weightEq (l) : |weight k (idx i l)|=(D l:ℚ)/(2*(k:ℚ)) :=
    congrFun (congrFun (physical_weight_recovery he prim sq π idx norm bound fit) i) l
  have full (l) (h : |weight k (idx i l)|=1) : D l=2*k := by
    have pos : 0<(k:ℚ) := by exact_mod_cast K
    have E := (div_eq_iff (by positivity : 2*(k:ℚ)≠0)).mp ((weightEq l).symm.trans h)
    exact_mod_cast (show (D l:ℚ)=2*(k:ℚ) by linarith)
  obtain ⟨s,S⟩ := (row_extremal he prim sq π idx norm bound fit i).2
  have js : j=s := by
    by_contra N
    have E := full j (S j N)
    omega
  obtain ⟨hp,dvd,_⟩ := Nat.mem_primeFactors.mp i.property
  refine ⟨i,j,v,k,hp,primitive_center_prime_mod_four hp dvd prim sq,small.1,small.2,den,?_⟩
  exact fun l ne => full l (S l (js ▸ ne))

/-- The denominator valuations are unchanged by the common square scale of
the original board. Both quantifiers over the other columns are physical. -/
theorem phase_relation_denominator_drop {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    {n : Fin 4 → ℤ} (ne : n≠0) (rel : (∏ j, gaussPhase (w j)^n j)^4=1) :
    let D := fun j => (normalizedCorner e (directions (g 0 0-g 1 1) (g 0 2-g 1 1) j)).den
    ∃ (p : ℕ) (j : Fin 4) (v k : ℕ), p.Prime ∧ p%4=1 ∧ 0<v ∧ v<k ∧
      (D j).factorization p=2*v ∧ ∀ l, l≠j → (D l).factorization p=2*k := by
  intro D
  obtain ⟨he,normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,k,a,b,z,root,pos,prim,inj,square,norm,fits,scale,phase⟩ :=
    AllScalesPhase.primitive_words he (by rw [←normal]; exact distinct) (by rw [←normal]; exact sq) w wn fit
  obtain ⟨π,idx,u,N,B,U,F,sub,_⟩ := physical_word_phase_relations pos prim inj square z norm fits
  have cols (j) : |offset (columnWords π (fun i => d.factorization i) idx j)|=|directions a b j| := by
    rw [←abs_offset_unit_mul (U j),←F,fits]
  have rz : (∏ j, gaussPhase (z j)^n j)^4=1 := by simpa only [phase] using rel
  let M := valuationMatrix d idx
  have mem : (fun j => (n j:ℚ))∈LinearMap.ker M.mulVecLin := sub (Submodule.subset_span ⟨n,rfl,rz⟩)
  have nonbot : LinearMap.ker M.mulVecLin≠⊥ := by
    intro E
    rw [E,Submodule.mem_bot] at mem
    exact SquarefreeResidualProfiles.cast_ne_zero ne mem
  have dim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank+Module.finrank ℚ (LinearMap.ker M.mulVecLin)=Module.finrank ℚ (Fin 4 → ℚ) at dim
  rw [Module.finrank_pi,Fintype.card_fin] at dim
  have Kpos : Module.finrank ℚ (LinearMap.ker M.mulVecLin)≠0 := fun h => nonbot (Submodule.finrank_eq_zero.mp h)
  obtain ⟨p,j,v,t,hp,split,vpos,vt,one,others⟩ :=
    rank_three_denominator_drop pos prim inj square π idx N B cols (by change M.rank≤3; omega)
  have ke : k≠0 := by intro Z; simp [Z] at root; omega
  have kq : (k:ℚ)≠0 := by exact_mod_cast ke
  have equal (l) : D l=(normalizedCorner d (directions a b l)).den := by
    apply congrArg Rat.den
    dsimp only [normalizedCorner]
    rw [scale l,root]
    push_cast
    rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 kq)]
  exact ⟨p,j,v,t,hp,split,vpos,vt,by rw [equal,one],fun l ne => by rw [equal,others l ne]⟩

#print axioms rank_three_denominator_drop
#print axioms phase_relation_denominator_drop
end MagicSquareCenter.PhaseRelations
