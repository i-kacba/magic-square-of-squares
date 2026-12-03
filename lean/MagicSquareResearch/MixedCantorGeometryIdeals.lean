import MagicSquareResearch.MixedCantorGeometryRing

/-! Ideal identities for interpolation and conjugation on the affine curve. -/
namespace MagicSquareCenter.MixedCantorGeometry
open Polynomial MixedCantorLog
noncomputable section

abbrev principal (a : Affine) : Ideal Affine := Ideal.span {a}
abbrev pair (a b : Affine) : Ideal Affine := Ideal.span {a,b}

private theorem first_mem (a b : Affine) : a∈pair a b := Ideal.subset_span (by simp)
private theorem second_mem (a b : Affine) : b∈pair a b := Ideal.subset_span (by simp)

private theorem pair_eq_sup (a b : Affine) : pair a b = principal a ⊔ principal b := by
  rw [← Ideal.span_union, Set.singleton_union]

private theorem pair_shift {a b k : Affine} : pair a (b+a*k) = pair a b := by
  exact Ideal.span_pair_add_left_mul (x := a) (y := b) (z := k)

/-- The two generators of a Mumford ideal are unchanged by replacing its
ordinate polynomial by a congruent one. -/
def mumford (A : Chart) : Ideal Affine := pair (base A.u) (Y-base A.v)

theorem mumford_congr {A : Chart} {w : ℚ[X]} (h : A.u∣w-A.v) :
    mumford A = pair (base A.u) (Y-base w) := by
  obtain ⟨q,hq⟩ := h
  have E := congrArg base hq
  rw [map_sub,map_mul] at E
  have e : Y-base w = (Y-base A.v)+base A.u*(-base q) := by
    linear_combination -E
  rw [e,pair_shift]
  rfl

def conjugate (A : Chart) : Chart := ⟨A.u,-A.v⟩

theorem conjugate_valid {A : Chart} (valid : Valid A) : Valid (conjugate A) := by
  simpa only [Valid,conjugate,natDegree_neg,neg_sq] using valid

private theorem half_two : base (C (1/2))*(2:Affine)=1 := by
  calc
    _ = base (C (1/2)*C 2) := by simp only [map_mul,map_ofNat]
    _ = _ := by rw [← map_mul]; norm_num

/-- A valid Mumford ideal times its conjugate is the principal ideal of u. -/
theorem mumford_mul_conjugate {A : Chart} (h : A.u∣curve-A.v^2) :
    mumford A * mumford (conjugate A) = principal (base A.u) := by
  obtain ⟨q,hq⟩ := h
  let a := base A.u
  let tm := Y-base A.v
  let tp := Y+base A.v
  have hn : tm*tp=a*base q := by
    change (Y-base A.v)*(Y+base A.v)=_
    rw [Y_sub_mul_add,hq,map_mul]
  have rewrite : mumford A * mumford (conjugate A) = pair a tm * pair a tp := by
    simp only [mumford,conjugate,map_neg,sub_neg_eq_add,a,tm,tp]
  rw [rewrite]
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · exact Ideal.mem_span_singleton.mpr ⟨_,hn⟩
  · let I := pair a tm * pair a tp
    let J : Ideal Affine := Submodule.colon I {a}
    have push {z : Affine} : z*a∈I → z∈J := Submodule.mem_colon_singleton.mpr
    have hu : a∈J := push (Ideal.mul_mem_mul (first_mem a tm) (first_mem a tp))
    have ht : tm∈J := push (Ideal.mul_mem_mul (second_mem a tm) (first_mem a tp))
    have hs : tp∈J := push (by
      rw [mul_comm tp a]
      exact Ideal.mul_mem_mul (first_mem a tm) (second_mem a tp))
    have hqJ : base q∈J := push (by
      rw [mul_comm,←hn]
      exact Ideal.mul_mem_mul (second_mem a tm) (second_mem a tp))
    have twice : 2*base A.v∈J := by
      convert J.sub_mem hs ht using 1
      dsimp [tm,tp]
      ring
    have hv : base A.v∈J := by
      have m := J.mul_mem_left (base (C (1/2))) twice
      rw [←mul_assoc,half_two,one_mul] at m
      exact m
    have ge : curve=A.v*A.v+q*A.u := by linear_combination hq
    have gd : curve.derivative=(A.v.derivative+A.v.derivative)*A.v+
        q.derivative*A.u+A.u.derivative*q := by
      simp only [ge,derivative_add,derivative_mul]
      ring
    have htop : J=⊤ := coprime_mem_top J
      (by
        simp only [ge,map_add,map_mul]
        exact J.add_mem (J.mul_mem_left _ hv) (J.mul_mem_left _ hu))
      (by
        simp only [gd,map_add,map_mul]
        exact J.add_mem (J.add_mem (J.mul_mem_left _ hv) (J.mul_mem_left _ hu)) (J.mul_mem_left _ hqJ))
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have one : (1:Affine)∈J := (Ideal.eq_top_iff_one J).mp htop
    simpa only [J,Submodule.mem_colon_singleton,smul_eq_mul,one_mul] using one

/-- The principal ideal of Y-W factors into three ideals with common
ordinate W. Repetition of an abscissa factor is allowed. -/
theorem interpolation_ideal {u v z w : ℚ[X]} {c : ℚ} (hc : c≠0)
    (h : curve-w^2=C c*(u*v)*z) :
    pair (base u) (Y-base w)*pair (base v) (Y-base w)*pair (base z) (Y-base w)=
      principal (Y-base w) := by
  let a := base u
  let b := base v
  let d := base z
  let t := Y-base w
  have fac : t*(Y+base w)=base (C c)*(a*b)*d := by
    change (Y-base w)*(Y+base w)=_
    rw [Y_sub_mul_add,h]
    simp only [map_mul,a,b,d]
  have cInv : base (C c⁻¹)*base (C c)=1 := by
    rw [←map_mul,←map_mul, inv_mul_cancel₀ hc,map_one,map_one]
  have abd : t∣a*b*d := by
    refine ⟨base (C c⁻¹)*(Y+base w),?_⟩
    calc
      _ = base (C c⁻¹)*(base (C c)*(a*b)*d) := by
        rw [show base (C c⁻¹)*(base (C c)*(a*b)*d)=(base (C c⁻¹)*base (C c))*(a*b*d) by ring,
          cInv,one_mul]
      _ = _ := by rw [←fac]; ring
  change pair a t*pair b t*pair d t=principal t
  apply le_antisymm
  · simp only [pair_eq_sup,Ideal.sup_mul,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,
      sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact ⟨⟨⟨abd,⟨b*d,by ring⟩⟩,⟨⟨a*d,by ring⟩,⟨t*d,by ring⟩⟩⟩,
      ⟨⟨⟨a*b,by ring⟩,⟨b*t,by ring⟩⟩,⟨⟨a*t,by ring⟩,⟨t*t,by ring⟩⟩⟩⟩
  · let I := pair a t*pair b t*pair d t
    let J : Ideal Affine := Submodule.colon I {t}
    have push {x : Affine} : x*t∈I → x∈J := Submodule.mem_colon_singleton.mpr
    have prod {x y k : Affine} (hx : x∈pair a t) (hy : y∈pair b t) (hk : k∈pair d t) :
        x*y*k∈I := Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) hk
    have hab : a*b∈J := push (prod (first_mem a t) (first_mem b t) (second_mem d t))
    have had : a*d∈J := push (by
      rw [mul_right_comm]; exact prod (first_mem a t) (second_mem b t) (first_mem d t))
    have hbd : b*d∈J := push (by
      rw [mul_comm,←mul_assoc]; exact prod (second_mem a t) (first_mem b t) (first_mem d t))
    have ht : t∈J.radical := Ideal.mem_radical_iff.mpr ⟨2,push (by
      rw [pow_two]; exact prod (second_mem a t) (second_mem b t) (second_mem d t))⟩
    have plus : Y+base w∈J := push (by
      rw [mul_comm,fac]
      simpa only [mul_assoc] using I.mul_mem_left (base (C c))
        (prod (first_mem a t) (first_mem b t) (first_mem d t)))
    have twice : 2*base w∈J.radical := by
      convert J.radical.sub_mem (Ideal.le_radical plus) ht using 1
      dsimp [t]
      ring
    have hw : base w∈J.radical := by
      have m := J.radical.mul_mem_left (base (C (1/2))) twice
      rw [←mul_assoc,half_two,one_mul] at m
      exact m
    have ge : curve=w*w+(C c*u)*(v*z) := by linear_combination h
    have gd : curve.derivative=(w.derivative+w.derivative)*w+
        C c*(u.derivative*(v*z)+v.derivative*(u*z)+z.derivative*(u*v)) := by
      simp only [ge,derivative_add,derivative_mul,derivative_C,zero_mul,zero_add]
      ring
    have htop : J.radical=⊤ := coprime_mem_top J.radical
      (by
        simp only [ge,map_add,map_mul]
        exact J.radical.add_mem (J.radical.mul_mem_left _ hw) (J.radical.mul_mem_left _ (Ideal.le_radical hbd)))
      (by
        simp only [gd,map_add,map_mul]
        exact J.radical.add_mem (J.radical.mul_mem_left _ hw)
          (J.radical.mul_mem_left _ (J.radical.add_mem
            (J.radical.add_mem (J.radical.mul_mem_left _ (Ideal.le_radical hbd))
              (J.radical.mul_mem_left _ (Ideal.le_radical had)))
            (J.radical.mul_mem_left _ (Ideal.le_radical hab)))))
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have one : (1:Affine)∈J := (Ideal.eq_top_iff_one J).mp (Ideal.radical_eq_top.mp htop)
    simpa only [J,Submodule.mem_colon_singleton,smul_eq_mul,one_mul] using one

theorem reduction_ideal {A B out : Chart} {W : ℚ[X]} {c : ℚ}
    (hA : A.u∣W-A.v) (hB : B.u∣W-B.v) (h : Reduction A B out W c) :
    mumford A * mumford B * mumford (conjugate out) = principal (Y-base W) := by
  have hout : (conjugate out).u∣W-(conjugate out).v := by
    simpa only [conjugate,sub_neg_eq_add] using h.2.2.2
  rw [mumford_congr hA,mumford_congr hB,mumford_congr hout]
  exact interpolation_ideal h.2.1 h.2.2.1

#print axioms mumford_mul_conjugate
#print axioms interpolation_ideal
#print axioms reduction_ideal

end
end MagicSquareCenter.MixedCantorGeometry

