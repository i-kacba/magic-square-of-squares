import MagicSquareResearch.MixedCantorGeometry

/-! Hermite form for ideals of the mixed affine curve. -/
namespace MagicSquareCenter.MixedMumfordNormal

open Polynomial MixedCantorLog MixedCantorGeometry
noncomputable section

abbrev R := ℚ[X]

private theorem im_Y_mul (x : Affine) : (Y*x).im=x.re := by simp [Y]
private theorem im_base_mul (a : R) (x : Affine) : (base a*x).im=a*x.im := by simp [base]
private theorem re_base_mul (a : R) (x : Affine) : (base a*x).re=a*x.re := by simp [base]

theorem principal_mul_pair (a b c : Affine) :
    principal a*pair b c=pair (a*b) (a*c) := by
  have pair_sup (x y : Affine) : pair x y=principal x⊔principal y := by
    rw [←Ideal.span_union,Set.singleton_union]
  rw [pair_sup b c,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton,←pair_sup]

/-- The ideal of ordinates of elements of an integral ideal, using the
basis 1,Y over the polynomial ring. -/
def ordinates (I : Ideal Affine) : Ideal R :=
  (I.restrictScalars R).map (QuadraticAlgebra.imₗ curve 0)

theorem mem_ordinates {I : Ideal Affine} {r : R} :
    r∈ordinates I ↔ ∃ z : Affine, z∈I ∧ z.im=r := by
  change r∈(I.restrictScalars R).map (QuadraticAlgebra.imₗ curve 0) ↔ _
  exact Submodule.mem_map

private theorem ordinates_ne_bot {I : Ideal Affine} (hI : I≠⊥) :
    ordinates I≠⊥ := by
  intro eq
  have P {z : Affine} (hz : z∈I) : z.im=0 := by
    have H := mem_ordinates.mpr ⟨z,hz,rfl⟩
    rwa [eq,Submodule.mem_bot] at H
  apply hI
  refine (Submodule.eq_bot_iff I).mpr (fun z hz => ?_)
  have hre : z.re=0 := im_Y_mul z ▸ P (I.mul_mem_left Y hz)
  exact QuadraticAlgebra.ext hre (P hz)

private theorem constants_ne_bot {I : Ideal Affine} (hI : I≠⊥) :
    Ideal.comap base I≠⊥ := by
  obtain ⟨z,hz,hzn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hstar : star z≠0 := by
    intro H
    exact hzn (by simpa using congrArg star H)
  have he : base z.norm = z * star z := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  have hm : z.norm∈Ideal.comap base I := by
    change base z.norm∈I
    rw [he,mul_comm]
    exact I.mul_mem_left _ hz
  intro eq
  rw [eq,Submodule.mem_bot] at hm
  exact mul_ne_zero hzn hstar (by rw [←he,hm,map_zero])

private theorem monic_generator (I : Ideal R) (hI : I≠⊥) :
    ∃ p : R, p.Monic ∧ Ideal.span {p}=I := by
  let f := Submodule.IsPrincipal.generator I
  have hf : f≠0 := fun h => hI ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr h)
  refine ⟨normalize f,monic_normalize hf,?_⟩
  rw [← Ideal.span_singleton_generator I]
  exact Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize f).symm

/-- After removing a nonzero polynomial scalar, any nonzero integral ideal
has a monic Mumford abscissa and satisfies the ordinate congruence. -/
theorem ideal_hermite {I : Ideal Affine} (hI : I≠⊥) :
    ∃ q : R, q.Monic ∧ ∃ A : Chart, A.u.Monic ∧ A.u∣curve-A.v^2 ∧
      I=principal (base q)*mumford A := by
  obtain ⟨p,hp,pgen⟩ := monic_generator _ (constants_ne_bot hI)
  obtain ⟨q,hq,qgen⟩ := monic_generator _ (ordinates_ne_bot hI)
  have hp_mem {a : R} : base a∈I ↔ p∣a := by
    change a∈Ideal.comap base I ↔ _
    rw [←pgen,Ideal.mem_span_singleton]
  have hq_mem {b : R} : b∈ordinates I ↔ q∣b := by
    rw [←qgen,Ideal.mem_span_singleton]
  obtain ⟨z,hz,hzIm⟩ := mem_ordinates.mp (hq_mem.mpr (dvd_refl q))
  have p_mem : base p∈I := hp_mem.mpr (dvd_refl p)
  have qdvd {x : Affine} (hx : x∈I) : q∣x.im :=
    hq_mem.mp (mem_ordinates.mpr ⟨x,hx,rfl⟩)
  have div_re {x : Affine} (hx : x∈I) : q∣x.re :=
    im_Y_mul x ▸ qdvd (I.mul_mem_left Y hx)
  obtain ⟨u,hu⟩ := div_re p_mem
  change p=q*u at hu
  obtain ⟨r,hr⟩ := div_re hz
  let A : Chart := ⟨u,-r⟩
  have z_form : z=base q*(Y-base A.v) := by
    apply QuadraticAlgebra.ext
    · simp [A,base,Y,hr]
    · simp [A,base,Y,hzIm]
  have gen : I=pair (base p) z := by
    apply le_antisymm
    · intro x hx
      obtain ⟨d,hd⟩ := qdvd hx
      have eq : x-base d*z = base (x.re-d*z.re) := by
        apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_sub,re_base_mul]
          rfl
        · simp only [QuadraticAlgebra.im_sub,im_base_mul,hd,hzIm]
          simp [base,mul_comm]
      have hmem : base (x.re-d*z.re)∈I := eq ▸ I.sub_mem hx (I.mul_mem_left _ hz)
      obtain ⟨c,hc⟩ := hp_mem.mp hmem
      apply Ideal.mem_span_pair.mpr
      refine ⟨base c,base d,?_⟩
      rw [hc,map_mul] at eq
      rw [mul_comm (base c)]
      exact (sub_eq_iff_eq_add.mp eq).symm
    · apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact p_mem
      · exact hz
  have norm_mem : base (q*(curve-A.v^2))∈I := by
    convert I.mul_mem_left (Y+base A.v) hz using 1
    symm
    calc
      _ = base q*((Y-base A.v)*(Y+base A.v)) := by rw [z_form]; ring
      _ = _ := by rw [Y_sub_mul_add,map_mul]
  have div : A.u∣curve-A.v^2 := by
    obtain ⟨c,hc⟩ := hp_mem.mp norm_mem
    refine ⟨c,mul_left_cancel₀ hq.ne_zero ?_⟩
    rwa [hu,mul_assoc] at hc
  refine ⟨q,hq,A,hq.of_mul_monic_left (hu ▸ hp),div,?_⟩
  rw [gen,mumford,principal_mul_pair,←z_form,←map_mul,←hu]

#print axioms ideal_hermite

end
end MagicSquareCenter.MixedMumfordNormal

