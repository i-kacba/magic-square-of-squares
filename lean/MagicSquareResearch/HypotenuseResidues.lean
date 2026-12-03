import MagicSquareResearch.CircleAxis
import MagicSquareResearch.CircleLocal

/-! Local restrictions on the common square class of the hypotenuses,
without fixing either triangle or a height bound. -/
namespace MagicSquareHypotenuse
open MagicSquareCenter MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCircleLocal

private def NonSquareUnits {p : ℕ} (x : ZMod p) : Prop :=
  (1+x=0 ∨ ¬IsSquare (1+x)) ∧ (1-x=0 ∨ ¬IsSquare (1-x))

private def Obstruction (p : ℕ) : Prop :=
  ∀ x : ZMod p, NonSquareUnits x → ∀ z : ZMod p, NonSquareUnits z →
    IsSquare (1+x*z) → IsSquare (1-x*z) →
    ∀ v : ZMod p, v^2=(1-x^2)*(1-z^2) → ¬(IsSquare (1+v) ∧ IsSquare (1-v))

private theorem table7 : Obstruction 7 := by
  unfold Obstruction NonSquareUnits IsSquare
  decide +kernel
private theorem table31 : Obstruction 31 := by
  unfold Obstruction NonSquareUnits IsSquare
  decide +kernel
private theorem table47 : Obstruction 47 := by
  unfold Obstruction NonSquareUnits IsSquare
  decide +kernel

private theorem residue_pair (T : Triangle) {p : ℕ} [Fact p.Prime]
    (two : IsSquare (2:ZMod p)) (htwo : (2:ZMod p) ≠ 0) :
    Pair (T.h:ZMod p) (T.a:ZMod p) := by
  have cast {n : ℤ} (q : IsSquare n) : IsSquare (n:ZMod p) := by
    obtain ⟨r,er⟩ := q
    exact ⟨r,by simp [er]⟩
  rcases axis_classes T with hh | hh
  · exact ⟨by simpa using cast hh.1.1,by simpa using cast hh.1.2⟩
  · have cancel (t : ZMod p) (sq : IsSquare (2*t)) : IsSquare t := by
      simpa [htwo] using sq.div two
    exact ⟨cancel _ (by simpa [mul_add] using cast hh.2.1),
      cancel _ (by simpa [mul_sub] using cast hh.2.2)⟩

private theorem nonsquares (T : Triangle) {p : ℕ} [Fact p.Prime]
    (two : IsSquare (2:ZMod p)) (htwo : (2:ZMod p) ≠ 0) (hn : ¬IsSquare (T.h:ZMod p)) :
    NonSquareUnits ((T.a:ZMod p)/(T.h:ZMod p)) := by
  have hu : (T.h:ZMod p) ≠ 0 := by intro e; exact hn (e ▸ IsSquare.zero)
  have f (v : ZMod p) (s : IsSquare ((T.h:ZMod p)*v)) : v=0 ∨ ¬IsSquare v := by
    by_cases zero : v=0
    · exact Or.inl zero
    · exact Or.inr fun sq => hn (by simpa [zero] using s.div sq)
  have ⟨a,b⟩ := residue_pair T two htwo
  have cancel : (T.h:ZMod p)*((T.a:ZMod p)/(T.h:ZMod p))=T.a := by field_simp
  exact ⟨f _ (by simpa [mul_add,cancel] using a),f _ (by simpa [mul_sub,cancel] using b)⟩

private theorem nonsquare_data (T S : Triangle) {e p : ℕ} [Fact p.Prime] (hn : ¬IsSquare (-1:ZMod p))
    (two : IsSquare (2:ZMod p)) (htwo : (2:ZMod p) ≠ 0) (nf : ¬IsSquare (T.h:ZMod p))
    (eq : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    let x := (T.a:ZMod p)/(T.h:ZMod p)
    let z := (S.a:ZMod p)/(S.h:ZMod p)
    let v := ((T.b:ZMod p)/(T.h:ZMod p))*((S.b:ZMod p)/(S.h:ZMod p))
    NonSquareUnits x ∧ NonSquareUnits z ∧ IsSquare (1+x*z) ∧ IsSquare (1-x*z) ∧
    v^2=(1-x^2)*(1-z^2) ∧ IsSquare (1+v) ∧ IsSquare (1-v) := by
  have hs := hyp_unit S hn
  have ht := hyp_unit T hn
  have product : IsSquare ((T.h:ZMod p)*S.h) := ⟨e,by simpa [pow_two] using (congrArg (fun n : ℕ => (n:ZMod p)) eq).symm⟩
  have ng : ¬IsSquare (S.h:ZMod p) := fun h => nf (by simpa [hs] using product.div h)
  let x : ZMod p := T.a / (T.h:ZMod p)
  let y : ZMod p := T.b / (T.h:ZMod p)
  let z : ZMod p := S.a / (S.h:ZMod p)
  let w : ZMod p := S.b / (S.h:ZMod p)
  obtain ⟨c2,cu,du,cv,dv⟩ := prescribed T S hn eq sq
  have c1 : x^2+y^2=1 := by
    have e₁ := congrArg (fun a : ℤ => (a:ZMod p)) T.circle
    push_cast at e₁
    dsimp [x,y]
    field_simp [ht]
    linear_combination e₁
  change z^2+w^2=1 at c2
  have relation : (y*w)^2=(1-x^2)*(1-z^2) := by
    rw [mul_pow,show y^2=1-x^2 by linear_combination c1, show w^2=1-z^2 by linear_combination c2]
  exact ⟨nonsquares T two htwo nf,nonsquares S two htwo ng,cu,du,relation,cv,dv⟩

private theorem hyp_square (T S : Triangle) {e p : ℕ} [Fact p.Prime] (hn : ¬IsSquare (-1:ZMod p))
    (two : IsSquare (2:ZMod p)) (htwo : (2:ZMod p) ≠ 0) (no : Obstruction p)
    (eq : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    IsSquare (T.h:ZMod p) ∧ IsSquare (S.h:ZMod p) := by
  have ht := hyp_unit T hn
  have product : IsSquare ((T.h:ZMod p)*S.h) := ⟨e,by simpa [pow_two] using (congrArg (fun n : ℕ => (n:ZMod p)) eq).symm⟩
  suffices hh : IsSquare (T.h:ZMod p) from ⟨hh,by simpa [ht] using product.div hh⟩
  by_contra nf
  obtain ⟨nx,nz,cu,du,relation,cv,dv⟩ := nonsquare_data T S hn two htwo nf eq sq
  exact no _ nx _ nz cu du _ relation ⟨cv,dv⟩

set_option synthInstance.maxSize 1024 in
private theorem table23 : ∀ x : ZMod 23, NonSquareUnits x → ∀ z : ZMod 23, NonSquareUnits z →
    IsSquare (1+x*z) → IsSquare (1-x*z) → ∀ v : ZMod 23, v^2=(1-x^2)*(1-z^2) →
    IsSquare (1+v) → IsSquare (1-v) → x^2=12 ∧ z^2=12 := by
  unfold NonSquareUnits IsSquare
  decide +kernel

/-- At the inert prime 23 the nontrivial hypotenuse class forces both
triangles onto diagonal directions modulo that prime. -/
theorem diagonal_at_23 (T S : Triangle) {e : ℕ} (nf : ¬IsSquare (T.h:ZMod 23))
    (eq : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    (T.a:ZMod 23)^2=(T.b:ZMod 23)^2 ∧ (S.a:ZMod 23)^2=(S.b:ZMod 23)^2 := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hn : ¬IsSquare (-1:ZMod 23) := by unfold IsSquare; decide
  obtain ⟨nx,nz,cu,du,relation,cv,dv⟩ := nonsquare_data T S hn
    (by unfold IsSquare; decide) (by decide) nf eq sq
  obtain ⟨xt,zs⟩ := table23 _ nx _ nz cu du _ relation cv dv
  have diag (R : Triangle) (h : ((R.a:ZMod 23)/(R.h:ZMod 23))^2=12) :
      (R.a:ZMod 23)^2=(R.b:ZMod 23)^2 := by
    have hu := hyp_unit R hn
    rw [div_pow] at h
    have e₁ := (div_eq_iff (pow_ne_zero 2 hu)).mp h
    have e₂ := congrArg (fun a : ℤ => (a:ZMod 23)) R.circle
    push_cast at e₂
    have one : (12+12:ZMod 23)=1 := by decide
    linear_combination 2*e₁-e₂+(R.h:ZMod 23)^2*one
  exact ⟨diag T xt,diag S zs⟩

#print axioms diagonal_at_23

theorem hypotenuse_residues (T S : Triangle) {e : ℕ} (eq : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    (IsSquare (T.h:ZMod 7) ∧ IsSquare (S.h:ZMod 7)) ∧
    (IsSquare (T.h:ZMod 31) ∧ IsSquare (S.h:ZMod 31)) ∧
    (IsSquare (T.h:ZMod 47) ∧ IsSquare (S.h:ZMod 47)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 47) := ⟨by decide⟩
  exact ⟨hyp_square T S (by unfold IsSquare; decide) (by unfold IsSquare; decide) (by decide) table7 eq sq,
    hyp_square T S (by unfold IsSquare; decide) (by unfold IsSquare; decide) (by decide) table31 eq sq,
    hyp_square T S (by unfold IsSquare; decide) (by unfold IsSquare; decide) (by decide) table47 eq sq⟩

private theorem remove_square (T : Triangle) {p s m : ℕ} [Fact p.Prime] (hn : ¬IsSquare (-1:ZMod p))
    (eq : T.h=s*m^2) (sq : IsSquare (T.h:ZMod p)) : IsSquare (s:ZMod p) := by
  have hc : (T.h:ZMod p)=(s:ZMod p)*(m:ZMod p)^2 := by simpa using congrArg (fun n : ℕ => (n:ZMod p)) eq
  have unit := hyp_unit T hn
  rw [hc] at unit sq
  have hm : (m:ZMod p)^2 ≠ 0 := (mul_ne_zero_iff.mp unit).2
  simpa [hm] using sq.div (IsSquare.sq (m:ZMod p))

theorem squareclass_residues (T S : Triangle) {e s m : ℕ} (rep : T.h=s*m^2) (eq : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    IsSquare (s:ZMod 7) ∧ IsSquare (s:ZMod 31) ∧ IsSquare (s:ZMod 47) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 47) := ⟨by decide⟩
  obtain ⟨h7,h31,h47⟩ := hypotenuse_residues T S eq sq
  exact ⟨remove_square T (by unfold IsSquare; decide) rep h7.1,
    remove_square T (by unfold IsSquare; decide) rep h31.1,
    remove_square T (by unfold IsSquare; decide) rep h47.1⟩

theorem excluded_classes (T S : Triangle) {e s m : ℕ} (rep : T.h=s*m^2) (eq : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    s≠73 ∧ s≠113 ∧ s≠137 := by
  obtain ⟨h7,h31,h47⟩ := squareclass_residues T S rep eq sq
  refine ⟨?_,?_,?_⟩ <;> rintro rfl
  · exact (by decide : ¬∃ r : ZMod 7, (73:ZMod 7)=r*r) h7
  · exact (by decide : ¬∃ r : ZMod 47, (113:ZMod 47)=r*r) h47
  · exact (by decide : ¬∃ r : ZMod 31, (137:ZMod 31)=r*r) h31

#print axioms squareclass_residues
#print axioms excluded_classes

#print axioms hypotenuse_residues
end MagicSquareHypotenuse
