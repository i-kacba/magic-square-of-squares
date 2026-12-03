import MagicSquareResearch.MixedCantorGeometry

/-! A repeated quadratic abscissa is a double even when its support is
also present in the complementary divisor. -/
namespace MagicSquareCenter.MixedKummerHalving
open Polynomial MixedCantorLog MixedCantorGeometry
open scoped nonZeroDivisors
noncomputable section

private abbrev FI := FractionalIdeal Affine⁰ (FractionRing Affine)

private theorem representative (A : Chart) (h : Valid A) :
    ∃ I : FIˣ, (I:FI)=(mumford A:FI) ∧
      classOf A=Additive.ofMul (ClassGroup.mk (FractionRing Affine) I) := by
  classical
  unfold classOf
  rw [dif_pos h]
  refine ⟨_,?_,rfl⟩
  apply IsUnit.unit_spec

private theorem class_double_of_square {A B : Chart} (a : Valid A) (b : Valid B)
    (sq : mumford A=mumford B*mumford B) : classOf A=2 • classOf B := by
  obtain ⟨I,iv,eqA⟩ := representative A a
  obtain ⟨J,jv,eqB⟩ := representative B b
  have E : I=J*J := Units.ext (by
    simp only [iv,Units.val_mul,jv,sq,FractionalIdeal.coeIdeal_mul])
  rw [eqA,eqB,E,map_mul,two_nsmul]
  rfl

/-- Squaring a Mumford ideal supported on a repeated abscissa requires
coprimality with its ordinate. Smoothness gives this even if g-v² vanishes
to order higher than two there. -/
theorem repeated_abscissa {out : Chart} (valid : Valid out) (a : ℚ)
    (sq : out.u=(X-C a)^2) :
    ∃ B : Chart, Valid B ∧ classOf out=2 • classOf B := by
  let U : ℚ[X] := X-C a
  let V := out.v %ₘ U
  have mon : U.Monic := monic_X_sub_C a
  have deg : U.natDegree=1 := natDegree_X_sub_C a
  have d : U^2∣curve-out.v^2 := sq ▸ valid.2.2.2.2
  have dU : U∣curve-out.v^2 := (dvd_pow_self U (by decide : 2≠0)).trans d
  have sub : U∣V-out.v := dvd_modByMonic_sub _ _
  have sub' : U∣out.v-V := dvd_sub_comm.mp sub
  have vb : Valid (⟨U,V⟩:Chart) := by
    refine ⟨mon,by change 0<U.natDegree; omega,by change U.natDegree≤2; omega,
      natDegree_modByMonic_lt out.v mon (fun e => by rw [e,natDegree_one] at deg; contradiction),?_⟩
    change U∣curve-V^2
    rw [show curve-V^2=(curve-out.v^2)+(out.v-V)*(out.v+V) by ring]
    exact dvd_add dU (sub'.mul_right _)
  have cop : IsCoprime out.v U := by
    apply IsRelPrime.isCoprime
    intro p pv pu
    have H : p^2∣curve := by
      rw [show curve=out.v^2+(curve-out.v^2) by ring]
      exact dvd_add (pow_dvd_pow_of_dvd pv 2) ((pow_dvd_pow_of_dvd pu 2).trans d)
    have sf : Squarefree curve := Polynomial.Separable.squarefree curve_coprime_derivative
    exact sf p (by simpa only [pow_two] using H)
  let u := base U
  let t := Y-base out.v
  let I := pair u t
  have um : u∈I := Ideal.subset_span (by simp)
  have tm : t∈I := Ideal.subset_span (by simp)
  have u2 : u*u∈I*I := Ideal.mul_mem_mul um um
  have ut : u*t∈I*I := Ideal.mul_mem_mul um tm
  have tt : t*t∈I*I := Ideal.mul_mem_mul tm tm
  obtain ⟨q,hq⟩ := d
  have tplus : t*(Y+base out.v)∈I*I := by
    change (Y-base out.v)*(Y+base out.v)∈I*I
    rw [Y_sub_mul_add,hq,map_mul,map_pow,pow_two]
    exact (I*I).mul_mem_right _ u2
  have vt2 : 2*(base out.v*t)∈I*I := by
    convert (I*I).sub_mem tplus tt using 1
    dsimp [t]; ring
  have half : base (C (1/2:ℚ))*2=1 := by
    calc
      _ = base (C (1/2)*C 2) := by simp only [map_mul,map_ofNat]
      _ = _ := by rw [←map_mul]; norm_num
  have vt : base out.v*t∈I*I := by
    have F := (I*I).mul_mem_left (base (C (1/2:ℚ))) vt2
    rwa [←mul_assoc,half,one_mul] at F
  obtain ⟨s,r,bez⟩ := cop
  have E : base s*base out.v+base r*u=1 := by
    simpa only [map_add,map_mul,map_one,u] using congrArg base bez
  have mem : t∈I*I := by
    have H := (I*I).add_mem ((I*I).mul_mem_left (base s) vt)
      ((I*I).mul_mem_left (base r) ut)
    rwa [←mul_assoc,←mul_assoc,←add_mul,E,one_mul] at H
  have prod : pair (u*u) t=I*I := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact u2
      · exact mem
    · change pair u t*pair u t≤pair (u*u) t
      rw [Ideal.span_pair_mul_span_pair]
      apply Ideal.span_le.mpr
      intro z hz
      have m : t∈pair (u*u) t := Ideal.subset_span (by simp)
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact Ideal.subset_span (by simp)
      · exact (pair (u*u) t).mul_mem_left _ m
      · exact (pair (u*u) t).mul_mem_right _ m
      · exact (pair (u*u) t).mul_mem_left _ m
  refine ⟨⟨U,V⟩,vb,class_double_of_square valid vb ?_⟩
  rw [mumford_congr (A:=(⟨U,V⟩:Chart)) sub']
  change pair (base out.u) t=I*I
  rw [sq,map_pow,pow_two]
  exact prod

#print axioms repeated_abscissa
end
end MagicSquareCenter.MixedKummerHalving
