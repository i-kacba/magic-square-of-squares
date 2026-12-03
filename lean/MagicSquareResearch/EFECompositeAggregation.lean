import MagicSquareResearch.EFECompositeRecovery

/-! Exact row matching and products for aggregating oriented prime rows. -/
namespace ThreePrimeResidual.EFEComposite
open FullPrime EFEExceptional

def blockExponent : Fin 3 → ℕ := ![2,1,1]

/-- An oriented row matches one of the block rows exactly when their
weights divided by their block exponents agree. Every EFE row has a
weight of magnitude one, so this condition forces an integral multiplier. -/
theorem row_matches_iff {t e : ℕ} (ht : 0<t) (he : 0<e) (M W : Fin 4 → ℤ)
    (unit_entry : ∃ i, M i = -1) :
    (∀ i, (t:ℤ)*W i=(e:ℤ)*M i) ↔
      ∃ k : ℕ, 0<k ∧ e=t*k ∧ ∀ i, W i=(k:ℤ)*M i := by
  constructor
  · intro aligned
    obtain ⟨i,hi⟩ := unit_entry
    have H := aligned i
    rw [hi,mul_neg_one] at H
    have hdiv : (t:ℤ) ∣ (e:ℤ) := by
      have D : (t:ℤ) ∣ -((e:ℤ)) := ⟨W i,H.symm⟩
      exact dvd_neg.mp D
    have N : t∣e := by exact_mod_cast hdiv
    obtain ⟨k,eq⟩ := N
    have kpos : 0<k := by
      by_contra! h
      have K : k=0 := by omega
      simp [K] at eq
      omega
    refine ⟨k,kpos,eq,?_⟩
    intro col
    have tz : (t:ℤ)≠0 := by exact_mod_cast Nat.ne_of_gt ht
    apply mul_left_cancel₀ tz
    rw [aligned col,eq,Nat.cast_mul,mul_assoc]
  · rintro ⟨k,_,rfl,h⟩ i
    rw [h,Nat.cast_mul,mul_assoc]

private theorem efe_unit_entry (m : Matrix) (row : Fin 3) : ∃ i, EFEExceptional.weights m row i= -1 := by
  fin_cases row
  · exact ⟨2,by cases m <;> decide⟩
  · exact ⟨0,by cases m <;> decide⟩
  · exact ⟨0,by cases m <;> decide⟩

theorem efe_row_matches (m : Matrix) (row : Fin 3) {e : ℕ} (he : 0<e) (W : Fin 4 → ℤ) :
    (∀ i, (blockExponent row:ℤ)*W i=(e:ℤ)*EFEExceptional.weights m row i) ↔
    ∃ k : ℕ, 0<k ∧ e=blockExponent row*k ∧ ∀ i, W i=(k:ℤ)*EFEExceptional.weights m row i := by
  have pos : 0<blockExponent row := by fin_cases row <;> decide
  exact row_matches_iff pos he _ _ (efe_unit_entry m row)

theorem factor_conjugate (a : G) (t w : ℤ) : factor (star a) t w = factor a t (-w) := by
  unfold factor
  rw [star_star,show t+-w=t-w by ring,show t-(-w)=t+w by ring,mul_comm]

theorem factor_list_prod (xs : List G) (t w : ℤ) :
    factor xs.prod t w=(xs.map (fun x => factor x t w)).prod := by
  induction xs with
  | nil => simp [factor]
  | cons x xs ih =>
    rw [List.prod_cons,List.map_cons,List.prod_cons,←ih]
    simp only [factor,mul_pow,star_mul]
    ring

/-- Each row's generator is already oriented to the selected block row. -/
structure PrimeRow where
  generator : G
  base : ℕ
  depth : ℕ
  prime : base.Prime
  odd : base%2=1
  positive : 0<depth
  norm : normZ generator=base

def aggregate (xs : List PrimeRow) : G := (xs.map (fun x => x.generator^x.depth)).prod

def aggregateNorm (xs : List PrimeRow) : ℕ := (xs.map (fun x => x.base^x.depth)).prod

theorem norm_aggregate (xs : List PrimeRow) : normZ (aggregate xs)=(aggregateNorm xs:ℤ) := by
  induction xs with
  | nil => simp [aggregate,aggregateNorm,normZ]
  | cons x xs ih =>
    change normZ (x.generator^x.depth * aggregate xs)=(↑(x.base^x.depth*aggregateNorm xs):ℤ)
    rw [normZ_mul,normZ_pow,x.norm,ih,Nat.cast_mul,Nat.cast_pow]

theorem factor_aggregate (xs : List PrimeRow) (t w : ℤ)
    (plus : 0≤t+w) (minus : 0≤t-w) :
    factor (aggregate xs) t w =
      (xs.map (fun x => factor x.generator ((x.depth:ℤ)*t) ((x.depth:ℤ)*w))).prod := by
  simp only [aggregate,factor_list_prod,List.map_map,Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  exact (EFEScaled.scale_factor x.generator x.depth t w plus minus).symm

theorem factor_efe_aggregate (xs : List PrimeRow) (m : Matrix) (row : Fin 3) (col : Fin 4) :
    factor (aggregate xs) (blockExponent row) (EFEExceptional.weights m row col) =
      (xs.map (fun x => factor x.generator ((x.depth:ℤ)*blockExponent row)
        ((x.depth:ℤ)*EFEExceptional.weights m row col))).prod := by
  apply factor_aggregate
  all_goals cases m <;> fin_cases row <;> fin_cases col <;> decide

/-- Positive depths ensure that disjointness of rational prime support is
exactly the coprimality condition on the two block norms. -/
theorem coprime_aggregateNorm_iff (xs ys : List PrimeRow) :
    (aggregateNorm xs).Coprime (aggregateNorm ys) ↔
      ∀ a ∈ xs, ∀ b ∈ ys, a.base≠b.base := by
  unfold aggregateNorm
  rw [Nat.coprime_list_prod_left_iff]
  constructor
  · intro H a am b bm
    have C := H (a.base^a.depth) (List.mem_map.mpr ⟨a,am,rfl⟩)
    have D := (Nat.coprime_list_prod_right_iff.mp C) (b.base^b.depth)
      (List.mem_map.mpr ⟨b,bm,rfl⟩)
    have E := (Nat.coprime_pow_right_iff b.positive _ _).mp D
    have F := (Nat.coprime_pow_left_iff a.positive _ _).mp E
    exact (Nat.coprime_primes a.prime b.prime).mp F
  · intro H n nm
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp nm
    apply Nat.coprime_list_prod_right_iff.mpr
    intro d dm
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp dm
    have C := (Nat.coprime_primes a.prime b.prime).mpr (H a am b bm)
    exact (C.pow_left _).pow_right _

theorem aggregate_primitive (xs : List PrimeRow)
    (distinct : xs.Pairwise (fun a b => a.base≠b.base)) :
    Primitive (aggregate xs) := by
  induction xs with
  | nil => simp [aggregate,Primitive]
  | cons a xs ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp distinct
    have P := primitive_gaussian_power a.prime a.odd a.norm a.depth
    change Primitive (a.generator^a.depth * aggregate xs)
    apply primitive_mul P (ih tail)
    rw [normZ_pow,a.norm,norm_aggregate,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
    have C := (coprime_aggregateNorm_iff [a] xs).mpr (by
      intro b bm c cm
      have eq : b=a := by simpa using bm
      subst b
      exact sep c cm)
    simpa [aggregateNorm] using C

theorem aggregate_odd (xs : List PrimeRow) : Odd (normZ (aggregate xs)) := by
  induction xs with
  | nil => simp [aggregate,normZ]
  | cons a xs ih =>
    have odd : Odd (a.base:ℤ) := by rw [Int.odd_iff]; exact_mod_cast a.odd
    change Odd (normZ (a.generator^a.depth * aggregate xs))
    rw [normZ_mul,normZ_pow,a.norm]
    exact odd.pow.mul ih

private theorem aggregateNorm_pos (xs : List PrimeRow) : 0<aggregateNorm xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    change 0<a.base^a.depth*aggregateNorm xs
    exact Nat.mul_pos (pow_pos a.prime.pos _) ih

theorem aggregate_norm_gt_one {xs : List PrimeRow} (nonempty : xs≠[]) :
    1<normZ (aggregate xs) := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons a xs =>
    rw [norm_aggregate]
    change 1<(↑(a.base^a.depth*aggregateNorm xs):ℤ)
    have grown : 1<a.base^a.depth := one_lt_pow₀ a.prime.one_lt (Nat.ne_of_gt a.positive)
    have C := aggregateNorm_pos xs
    have L : a.base^a.depth≤a.base^a.depth*aggregateNorm xs := by
      simpa only [mul_one] using Nat.mul_le_mul_left (a.base^a.depth) (show 1≤aggregateNorm xs by omega)
    exact_mod_cast grown.trans_le L


theorem coprime_norm_aggregates_iff (xs ys : List PrimeRow) :
    (normZ (aggregate xs)).natAbs.Coprime (normZ (aggregate ys)).natAbs ↔
      ∀ a ∈ xs, ∀ b ∈ ys, a.base≠b.base := by
  simpa only [norm_aggregate,Int.natAbs_natCast] using coprime_aggregateNorm_iff xs ys

/-- Under the actual EFE layout, three nonempty groups of distinct prime
rows with disjoint supports furnish a composite-block realization. -/
theorem realization_of_aggregates (m : Matrix) {xs ys zs : List PrimeRow}
    (xn : xs≠[]) (yn : ys≠[]) (zn : zs≠[])
    (xp : xs.Pairwise (fun a b => a.base≠b.base))
    (yp : ys.Pairwise (fun a b => a.base≠b.base))
    (zp : zs.Pairwise (fun a b => a.base≠b.base))
    (xy : ∀ a ∈ xs, ∀ b ∈ ys, a.base≠b.base)
    (xz : ∀ a ∈ xs, ∀ b ∈ zs, a.base≠b.base)
    (yz : ∀ a ∈ ys, ∀ b ∈ zs, a.base≠b.base)
    (layout : HasLayout m (aggregate xs) (aggregate ys) (aggregate zs)) :
    Realization m (aggregate xs) (aggregate ys) (aggregate zs) :=
  ⟨aggregate_primitive xs xp,aggregate_primitive ys yp,aggregate_primitive zs zp,
    aggregate_odd xs,aggregate_odd ys,aggregate_odd zs,
    aggregate_norm_gt_one xn,aggregate_norm_gt_one yn,aggregate_norm_gt_one zn,
    (coprime_norm_aggregates_iff xs ys).mpr xy,
    (coprime_norm_aggregates_iff xs zs).mpr xz,
    (coprime_norm_aggregates_iff ys zs).mpr yz,layout⟩

#print axioms realization_of_aggregates


#print axioms efe_row_matches
#print axioms factor_efe_aggregate
#print axioms coprime_aggregateNorm_iff
#print axioms aggregate_primitive
#print axioms aggregate_odd
#print axioms aggregate_norm_gt_one
end ThreePrimeResidual.EFEComposite

