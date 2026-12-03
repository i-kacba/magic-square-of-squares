import MagicSquareResearch.TwoDirectionCompositeBlock
import MagicSquareResearch.EFECompositeAggregation

/-! Arithmetic of the factors in a coherent group of prime rows. -/
namespace TwoDirectionComposite

open ThreePrimeResidual EFEComposite

/-- Multiply the factors from the original rows in a column. -/
def rowWord (rows : List PrimeRow) (weight : PrimeRow → ℤ) : G :=
  (rows.map (fun a => factor a.generator (a.depth:ℤ) (weight a))).prod

private theorem factor_norm (a : PrimeRow) {v : ℤ} (lo : -(a.depth:ℤ)≤v) (hi : v≤a.depth) :
    normZ (factor a.generator (a.depth:ℤ) v)=(a.base:ℤ)^(2*a.depth) := by
  rw [factor,normZ_mul,normZ_pow,normZ_pow,normZ_star,a.norm,←pow_add]
  congr 1
  omega

theorem rowWord_norm (rows : List PrimeRow) (weight : PrimeRow → ℤ)
    (bounds : ∀ a∈rows, -(a.depth:ℤ)≤weight a ∧ weight a≤a.depth) :
    normZ (rowWord rows weight)=(normZ (aggregate rows))^2 := by
  induction rows with
  | nil => simp [rowWord,aggregate,normZ]
  | cons a xs ih =>
    change normZ (factor a.generator (a.depth:ℤ) (weight a)*rowWord xs weight)=
      (normZ (a.generator^a.depth*aggregate xs))^2
    have H := bounds a (by simp)
    rw [normZ_mul,factor_norm a H.1 H.2,ih (fun b hb => bounds b (by simp [hb])),
      normZ_mul,normZ_pow,a.norm,mul_pow,←pow_mul,Nat.mul_comm a.depth 2]

theorem rowWord_extreme (rows : List PrimeRow) (weight : PrimeRow → ℤ) (side : Bool)
    (h : ∀ a∈rows, weight a=(a.depth:ℤ)*StageTwo.weight side) :
    rowWord rows weight = (if side then (aggregate rows)^2 else star ((aggregate rows)^2)) := by
  have E := factor_aggregate rows 1 (StageTwo.weight side) (by cases side <;> decide)
    (by cases side <;> decide)
  have K : rowWord rows weight=factor (aggregate rows) 1 (StageTwo.weight side) := by
    rw [E]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a ha
    rw [mul_one,h a ha]
  rw [K]
  cases side <;> norm_num [factor,StageTwo.weight,star_pow,Int.toNat]

/-- At each prime of the group, an interior allocation supplies both
conjugates, so its rational prime divides the exceptional word. -/
theorem exceptional_factor_product_dvd (rows : List PrimeRow) (weight : PrimeRow → ℤ)
    (interior : ∀ a∈rows, -(a.depth:ℤ)<weight a ∧ weight a<a.depth)
    {p : ℕ} (hp : p.Prime) (pd : p∣(normZ (aggregate rows)).natAbs) :
    (p:G)∣rowWord rows weight := by
  rw [norm_aggregate,Int.natAbs_natCast] at pd
  induction rows with
  | nil =>
    have H : p∣1 := pd
    exact (hp.not_dvd_one H).elim
  | cons a xs ih =>
    change p∣a.base^a.depth*aggregateNorm xs at pd
    change (p:G)∣factor a.generator (a.depth:ℤ) (weight a)*rowWord xs weight
    rcases hp.dvd_mul.mp pd with h|h
    · have eq := (Nat.prime_dvd_prime_iff_eq hp a.prime).mp (hp.dvd_of_dvd_pow h)
      have I := interior a (by simp)
      apply dvd_mul_of_dvd_left
      rw [eq,TwoPrimeCenter.norm_factor a.norm,factor]
      exact mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
    · exact dvd_mul_of_dvd_right (ih (fun b hb => interior b (by simp [hb])) h) _

/-- Once a group shares the omitted column and the other three signs, its
actual prime factors instantiate the composite arithmetic input. -/
def Block.of_rows (rows : List PrimeRow) (nonempty : rows≠[])
    (distinct : rows.Pairwise (fun a b => a.base≠b.base))
    (weight : PrimeRow → Fin 4 → ℤ) (o : Fin 4) (sign : Fin 4 → Bool)
    (bounds : ∀ a∈rows, ∀ j, -(a.depth:ℤ)≤weight a j ∧ weight a j≤a.depth)
    (extreme : ∀ j≠o, ∀ a∈rows, weight a j=(a.depth:ℤ)*StageTwo.weight (sign j))
    (interior : ∀ a∈rows, -(a.depth:ℤ)<weight a o ∧ weight a o<a.depth) : Block where
  generator := aggregate rows
  word := fun j => rowWord rows (fun a => weight a j)
  omitted := o
  primitive := aggregate_primitive rows distinct
  odd := aggregate_odd rows
  large := aggregate_norm_gt_one nonempty
  norm_word := fun j => rowWord_norm rows _ (fun a ha => bounds a ha j)
  extreme := by
    intro j hj
    have H := rowWord_extreme rows _ (sign j) (extreme j hj)
    cases e : sign j
    · exact Or.inr (by simpa only [e,Bool.false_eq_true,if_false] using H)
    · exact Or.inl (by simpa only [e,if_true] using H)
  exceptional_dvd := fun _ => exceptional_factor_product_dvd rows _ interior

#print axioms Block.of_rows
end TwoDirectionComposite
