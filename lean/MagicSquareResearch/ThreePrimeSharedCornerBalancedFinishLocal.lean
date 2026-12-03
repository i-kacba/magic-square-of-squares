import MagicSquareResearch.ThreePrimeSharedCornerBalancedPatterns

/-! Both projections at the retained balanced edge, including the shared corner. -/
namespace ThreePrimeResidual.SharedCornerBalanced.Finish
open MagicSquareCenter
open SharedCornerBalanced (Fits projection_reduce)

abbrev Sign (e : ℤ) : Prop := e=1 ∨ e= -1

/-- Signs in the exact equations after solving for the common corner and the
unbalanced edge in terms of the other corner and balanced edge. -/
def cornerSign (t : Fin 4) : ℤ := if t.val=2 then -1 else 1
def cornerEdgeSign (s t : Fin 4) : ℤ := if s.val=1 ∧ t.val=3 then -1 else 1
def edgeSign (s t : Fin 4) : ℤ := if s.val=0 ∧ t.val=2 then -1 else 1
def edgeEdgeSign (s : Fin 4) : ℤ := if s.val=0 then 1 else -1

theorem physical_equations {s t u v : Fin 4} (sc : s.val<2) (uc : u.val<2)
    (te : 2 ≤ t.val) (ve : 2 ≤ v.val) (us : u≠s) (vt : v≠t) (x y : ℤ) :
    directions x y s = cornerSign t * directions x y u + cornerEdgeSign s t * directions x y t ∧
    directions x y v = 2*edgeSign s t * directions x y u + edgeEdgeSign s * directions x y t := by
  fin_cases s <;> fin_cases u <;> fin_cases t <;> fin_cases v <;>
    norm_num [directions,cornerSign,cornerEdgeSign,edgeSign,edgeEdgeSign] at * <;> ring

private theorem signed {W : G} {x y : ℤ} {j : Fin 4} (H : Fits W x y j) :
    ∃ e : ℤ, Sign e ∧ e*offset W=directions x y j := by
  rcases abs_eq_abs.mp H with h | h
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  · exact ⟨-1,Or.inr rfl,by simp [h]⟩

private theorem cornerSign_ok (t : Fin 4) : Sign (cornerSign t) := by
  unfold cornerSign
  split <;> simp [Sign]

/-- At the simple prime square, both retained-edge equations use the same
integer signs. The corner comparison sees the smaller residual block. -/
theorem r_comparisons {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {R T D : G} (NR : normZ R=r) (unitT : ∀ f : G →+* ZMod (r^2), IsUnit (f T))
    {s t u v : Fin 4} (sc : s.val<2) (uc : u.val<2)
    (te : 2 ≤ t.val) (ve : 2 ≤ v.val) (us : u≠s) (vt : v≠t)
    {x y : ℤ} (dr : (↑(r^2):ℤ) ∣ directions x y t)
    (Fs : Fits ((R^2*T)*star D) x y s) (Fu : Fits ((R^2*T)*D) x y u)
    (Fv : Fits (R^2*star (T*D)) x y v) :
    ∃ (f : G →+* ZMod (r^2)) (es eu ev : ℤ), Sign es ∧ Sign eu ∧ Sign ev ∧
      (es:ZMod (r^2))*f (star D)^2=(cornerSign t:ZMod (r^2))*(eu:ZMod (r^2))*f D^2 ∧
      (ev:ZMod (r^2))*f (star (T*D))^2=
        2*(edgeSign s t:ZMod (r^2))*(eu:ZMod (r^2))*f (T*D)^2 := by
  obtain ⟨es,Ss,Es⟩ := signed Fs
  obtain ⟨eu,Su,Eu⟩ := signed Fu
  obtain ⟨ev,Sv,Ev⟩ := signed Fv
  obtain ⟨C⟩ := component hr ro ((normZ_star R).trans NR)
  let f := C.f
  have K : f (star (R^2))^2=0 := by
    change C.f (star (R^2))^2=0
    rw [star_pow,map_pow,C.kill,zero_pow (by decide)]
  have U : IsUnit (f (R^2)) := by
    have H : IsUnit (f R) := by simpa only [f,star_star] using C.other
    simpa only [map_pow] using H.pow 2
  have Kt : f (star (R^2*T))^2=0 := by
    rw [star_mul,map_mul,mul_pow,K,mul_zero]
  have Ut : IsUnit (f (R^2*T)) := by rw [map_mul]; exact U.mul (unitT f)
  have zeroT : (directions x y t:ZMod (r^2))=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dr
  obtain ⟨H,J⟩ := physical_equations sc uc te ve us vt x y
  have E₁ : (es:ZMod (r^2))*(offset ((R^2*T)*star D):ZMod (r^2))=
      ((cornerSign t*eu:ℤ):ZMod (r^2))*(offset ((R^2*T)*D):ZMod (r^2)) := by
    rw [←Es,←Eu] at H
    have E := congrArg (Int.castRingHom (ZMod (r^2))) H
    simp only [map_add,map_mul] at E
    simp only [Int.coe_castRingHom,zeroT,mul_zero,add_zero] at E
    simpa only [Int.cast_mul,mul_assoc] using E
  have E₂ : (ev:ZMod (r^2))*(offset (R^2*star (T*D)):ZMod (r^2))=
      ((2*edgeSign s t*eu:ℤ):ZMod (r^2))*(offset (R^2*(T*D)):ZMod (r^2)) := by
    rw [←Ev,←Eu] at J
    have E := congrArg (Int.castRingHom (ZMod (r^2))) J
    simp only [map_add,map_mul,map_ofNat] at E
    simp only [Int.coe_castRingHom,zeroT,mul_zero,add_zero] at E
    simpa only [Int.cast_mul,Int.cast_ofNat,mul_assoc] using E
  exact ⟨f,es,eu,ev,Ss,Su,Sv,
    by simpa only [Int.cast_mul] using projection_reduce f Ut Kt E₁,
    by simpa only [Int.cast_mul,Int.cast_ofNat] using projection_reduce f U K E₂⟩

/-- The first comparison of the simultaneous reduction is an axis condition
on the square of the residual block. -/
theorem corner_comparison {A : Type*} [CommRing A] {f : G →+* A} {D : G}
    {e g : ℤ} {t : Fin 4} (E : Sign e) (G' : Sign g)
    (h : (e:A)*f (star D)^2=(cornerSign t:A)*(g:A)*f D^2) :
    PM (f (D^2)) (f (star (D^2))) := by
  rw [star_pow,map_pow,map_pow]
  rcases E with a|a <;> rcases G' with b|b <;> rcases cornerSign_ok t with c|c
  all_goals
    rw [a,b,c] at h
    norm_num at h
    first | exact Or.inl (by first | linear_combination h | linear_combination -h)
          | exact Or.inr (by first | linear_combination h | linear_combination -h)

private theorem edgeSign_ok (s t : Fin 4) : Sign (edgeSign s t) := by
  unfold edgeSign
  split <;> simp [Sign]

private theorem cast_sign_unit {A : Type*} [CommRing A] {e : ℤ} (h : Sign e) :
    IsUnit (e:A) := by
  rcases h with rfl | rfl <;> simp

/-- Eliminate the shared sign and the unit square of the residual block.
The factor two from the edge remains on the complementary block. -/
theorem coupled_edge {A : Type*} [CommRing A] {f : G →+* A} {T D : G}
    {s t : Fin 4} {es eu ev : ℤ} (Es : Sign es) (Eu : Sign eu) (Ev : Sign ev)
    (UD : IsUnit (f D))
    (h : (es:A)*f (star D)^2=(cornerSign t:A)*(eu:A)*f D^2)
    (k : (ev:A)*f (star (T*D))^2=2*(edgeSign s t:A)*(eu:A)*f (T*D)^2) :
    PM (f (star (T^2))) (2*f (T^2)) := by
  rw [star_mul',map_mul,map_mul,mul_pow,mul_pow] at k
  have E : (ev:A)*(cornerSign t:A)*f (star T)^2 =
      2*(edgeSign s t:A)*(es:A)*f T^2 := by
    apply ((cast_sign_unit Eu).mul (UD.pow 2)).mul_left_inj.mp
    calc
      _ = (ev:A)*(f (star T)^2*((cornerSign t:A)*(eu:A)*f D^2)) := by ring
      _ = (es:A)*((ev:A)*(f (star T)^2*f (star D)^2)) := by rw [←h]; ring
      _ = _ := by rw [k]; ring
  rw [star_pow,map_pow,map_pow]
  rcases Es with a|a <;> rcases Ev with b|b <;> rcases cornerSign_ok t with c|c <;>
    rcases edgeSign_ok s t with d|d
  all_goals
    rw [a,b,c,d] at E
    norm_num at E
    first | exact Or.inl (by first | linear_combination E | linear_combination -E)
          | exact Or.inr (by first | linear_combination E | linear_combination -E)

#print axioms physical_equations
#print axioms r_comparisons
#print axioms corner_comparison
#print axioms coupled_edge
end ThreePrimeResidual.SharedCornerBalanced.Finish

