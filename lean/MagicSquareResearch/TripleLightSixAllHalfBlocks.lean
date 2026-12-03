import MagicSquareResearch.TripleLightSixAllHalfComposite
import MagicSquareResearch.AllDepthTripleLightDivisor

/-! Partition all half-heavy rows by their three light tags. -/
namespace MagicSquareCenter.TripleLightSixAllHalf
open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations
open AllDepthTripleLight (side onSide pattern onSide_weight columnSign all_half_three_tags)
open EFEComposite (PrimeRow aggregate aggregateNorm norm_aggregate aggregate_primitive
  aggregate_odd aggregate_norm_gt_one coprime_aggregateNorm_iff)
open ThreePrimeResidual.SharedCornerBalanced (Fits)

private theorem side_block (r c : Bool) (x : G) {k t : ℕ} (ht : t≤2*k) :
    side c (TwoPrimeCenter.block x k t) =
      TwoPrimeCenter.block (side r x) k (onSide r c k t) := by
  have E : 2*k-(2*k-t)=t := by omega
  cases r <;> cases c <;> simp [side,onSide,TwoPrimeCenter.block,E,star_pow,star_mul] <;> ac_rfl

private def layer (h j t : Fin 4) : G →* G where
  toFun z := if j=h then z^3*star z else if j=t then (star z)^4 else z^4
  map_one' := by split <;> simp
  map_mul' x y := by
    split
    · simp [star_mul,mul_pow]
      ring
    · split <;> simp [star_mul,mul_pow,mul_comm]

private theorem layer_eq (v : G) (d : ℕ) {h j t : Fin 4} {idx : ℕ}
    (I : idx = if j=h then 3*d else if j=t then 0 else 4*d) :
    TwoPrimeCenter.block v (2*d) idx = layer h j t (v^d) := by
  rw [I]
  by_cases J : j=h
  · have E : 2*(2*d)-3*d=d := by omega
    simp [J,TwoPrimeCenter.block,layer,E,←pow_mul,show d*3=3*d by omega]
  · by_cases T : j=t
    · have J' : t≠h := fun eq => J (T.trans eq)
      have E : 2*(2*d)=d*4 := by omega
      simp [T,J',TwoPrimeCenter.block,layer,E,←pow_mul,star_pow]
    · have E : 2*(2*d)-4*d=0 := by omega
      simp [J,T,TwoPrimeCenter.block,layer,E,←pow_mul,show d*4=4*d by omega]

/-- Every all-half layout at arbitrary depth excludes a heavy corner.
The three full norm blocks are grouped by their actual light tags. -/
theorem physical_composite_corner_excluded {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ))
    (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, Fits (columnWords π (fun i => e.factorization i) idx j) a b j)
    (heavy : Fin 4) (sg : Fin 4 → Bool) (tag : e.primeFactors → Fin 4) (r : e.primeFactors → Bool)
    (light : ∀ i, tag i ≠ heavy) (corner : heavy.val < 2)
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) true j) : False := by
  classical
  let c := columnSign heavy sg
  let k (i : e.primeFactors) := e.factorization i
  let d (i : e.primeFactors) := k i/2
  let V (i : e.primeFactors) := side (r i) (π i)
  have weightEq (i : e.primeFactors) (j : Fin 4) :
      weight (k i) (onSide (r i) (c j) (k i) (idx i j))=pattern heavy (tag i) true j :=
    (onSide_weight (r i) (c j) (bound i j)).trans (row i j)
  have depth (i : e.primeFactors) : k i=2*d i ∧ 0<d i := by
    have H := weightEq i heavy
    rw [pattern,if_pos rfl,if_pos rfl] at H
    obtain ⟨l,L,K,_⟩ := AllDepthTripleLight.half_depth (BinaryDepthPhase.depth_pos he i)
      (by rw [H]; norm_num)
    change k i=2*l at K
    change k i=2*(k i/2) ∧ 0<k i/2
    omega
  have normalized (i : e.primeFactors) (j : Fin 4) :
      onSide (r i) (c j) (k i) (idx i j) =
        if j=heavy then 3*d i else if j=tag i then 0 else 4*d i := by
    let m := onSide (r i) (c j) (k i) (idx i j)
    change m=_
    have H := (div_eq_iff (show (k i:ℚ)≠0 by exact_mod_cast (BinaryDepthPhase.depth_pos he i).ne')).mp
      (weightEq i j)
    have D : (k i:ℚ)=2*(d i:ℚ) := by exact_mod_cast (depth i).1
    change (m:ℚ)-(k i:ℚ)=_ at H
    rw [D] at H
    by_cases J : j=heavy
    · have A : (m:ℚ)=3*(d i:ℚ) := by norm_num [pattern,J] at H; linarith
      simpa [J] using (show m=3*d i by exact_mod_cast A)
    · by_cases T : j=tag i
      · subst j
        have A : (m:ℚ)=0 := by
          norm_num [pattern,J] at H
          exact_mod_cast H
        simpa [J] using (show m=0 by exact_mod_cast A)
      · have A : (m:ℚ)=4*(d i:ℚ) := by norm_num [pattern,J,T] at H; linarith
        simpa [J,T] using (show m=4*d i by exact_mod_cast A)
  let fiber (t : Fin 4) := Finset.univ.filter (fun i : e.primeFactors => tag i=t)
  let P (t : Fin 4) := ∏ i ∈ fiber t,V i^d i
  have W (j : Fin 4) : Fits (∏ t : Fin 4,layer heavy j t (P t)) a b j := by
    have E : side (c j) (columnWords π k idx j) = ∏ t : Fin 4,layer heavy j t (P t) := by
      calc
        _ = ∏ i : e.primeFactors,side (c j) (TwoPrimeCenter.block (π i) (k i) (idx i j)) := by
          cases c j <;> simp [side,columnWords,star_prod]
        _ = ∏ i : e.primeFactors,layer heavy j (tag i) (V i^d i) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [side_block (r i) (c j) (π i) (bound i j)]
          change TwoPrimeCenter.block (V i) (k i) (onSide (r i) (c j) (k i) (idx i j))=_
          calc
            _ = TwoPrimeCenter.block (V i) (2*d i) (onSide (r i) (c j) (k i) (idx i j)) :=
              congrArg (fun depth => TwoPrimeCenter.block (V i) depth
                (onSide (r i) (c j) (k i) (idx i j))) (depth i).1
            _ = _ := layer_eq (V i) (d i) (normalized i j)
        _ = ∏ t : Fin 4, ∏ i ∈ fiber t,layer heavy j t (V i^d i) := by
          rw [← Finset.prod_fiberwise Finset.univ tag (fun i => layer heavy j (tag i) (V i^d i))]
          apply Finset.prod_congr rfl
          intro t _
          apply Finset.prod_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by
          apply Finset.prod_congr rfl
          intro t _
          change (∏ i ∈ fiber t, layer heavy j t (V i^d i)) =
            layer heavy j t (∏ i ∈ fiber t, V i^d i)
          rw [map_prod]
    rw [←E]
    have absSide (s : Bool) (z : G) : |offset (side s z)|=|offset z| := by
      cases s <;> simp [side,offset,←star_pow,Zsqrtd.im_star]
    exact (absSide _ _).trans (fit j)
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have odd (i : e.primeFactors) : (i:ℕ)%2=1 := by
    have H := primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq
    omega
  let A (i : e.primeFactors) : PrimeRow :=
    ⟨V i,i,d i,(hp i).1,odd i,(depth i).2,by
      have E (u : Bool) (z : G) : normZ (side u z)=normZ z := by cases u <;> simp [side,normZ_star]
      exact (E _ _).trans (norm i)⟩
  let rows (t : Fin 4) := (fiber t).toList.map A
  let N (t : Fin 4) := aggregateNorm (rows t)
  have Prow (t : Fin 4) : P t=aggregate (rows t) := by
    simp only [P,rows,aggregate,List.map_map,Finset.prod_map_toList]
    rfl
  have NP (t : Fin 4) : normZ (P t)=N t := by rw [Prow,norm_aggregate]
  have NPprim (t : Fin 4) : EFEComposite.Primitive (P t) := by
    rw [Prow]
    apply aggregate_primitive
    apply List.pairwise_map.mpr
    exact (fiber t).nodup_toList.imp (fun ne eq => ne (Subtype.val_injective eq))
  have NPo (t : Fin 4) : Odd (N t) := by
    have I := aggregate_odd (rows t)
    rw [←Prow,NP] at I
    exact_mod_cast I
  have hits := all_half_three_tags he distinct π idx bound fit heavy sg tag r light row
  have NPgt (t : Fin 4) (th : t≠heavy) : 1<N t := by
    obtain ⟨i,hi⟩ := hits t th
    have nonempty : rows t≠[] := by
      have M : A i ∈ rows t := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),rfl⟩
      intro z
      simp [z] at M
    have K := aggregate_norm_gt_one nonempty
    rw [←Prow,NP] at K
    exact_mod_cast K
  have cop {t u : Fin 4} (ne : t≠u) : (N t).Coprime (N u) := by
    apply (coprime_aggregateNorm_iff (rows t) (rows u)).mpr
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    intro eq
    have H : i=j := Subtype.val_injective eq
    subst j
    exact ne (((Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2).symm.trans
      ((Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2))
  have hP : P heavy=1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact (light i (Finset.mem_filter.mp hi).2).elim
  have haveLight : ∀ h : Fin 4, (Finset.univ.erase h).Nonempty := by decide +kernel
  obtain ⟨l,L,mini⟩ := Finset.exists_min_image (Finset.univ.erase heavy) N (haveLight heavy)
  have lh : l≠heavy := (Finset.mem_erase.mp L).1
  have enumerate : ∀ h l : Fin 4, l≠h → ∃ j k : Fin 4,
      j≠k ∧ j≠l ∧ k≠l ∧ j≠h ∧ k≠h ∧ ({h,j,k,l}:Finset (Fin 4))=Finset.univ := by
    decide +kernel
  obtain ⟨j,u,ju,jl,ul,jh,uh,F⟩ := enumerate heavy l lh
  have larger (t : Fin 4) (th : t≠heavy) (lt : l≠t) : N l<N t := by
    apply lt_of_le_of_ne (mini t (by simp [th]))
    intro eq
    have last := cop lt
    rw [←eq] at last
    have one : N l=1 := by simpa using last
    exact (NPgt l lh).ne' one
  have F0 := W j
  have F1 := W u
  have FH := W heavy
  rw [←F] at F0 F1 FH
  simp [Finset.prod_insert,ju,jl,ul,jh,uh,Ne.symm jh,Ne.symm uh,Ne.symm lh,Ne.symm ju,
    layer,hP] at F0 F1 FH
  apply composite_corner_excluded (cop ju) (NPo l) (NPo j) (NPo u) (NPgt l lh)
    (larger j jh jl.symm) (larger u uh ul.symm) (NP j) (NP u) (NP l)
    (NPprim j) (NPprim u) (NPprim l) jh uh corner
  · convert F0 using 1
    unfold lightWord
    ring
  · convert F1 using 1
    unfold lightWord
    ring
  · convert FH using 1
    unfold heavyWord
    ring

#print axioms physical_composite_corner_excluded
end MagicSquareCenter.TripleLightSixAllHalf

