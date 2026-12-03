import MagicSquareResearch.CircleHeight

/-! A residue test on the first primitive triangle, uniform in the second. -/
namespace MagicSquareCircleLocal
open MagicSquareCenter MagicSquareCircleHeight

def Pass {p : ℕ} [Fact p.Prime] (a b h : ZMod p) : Prop :=
  ∃ z w : ZMod p, z^2+w^2=1 ∧
    IsSquare (1+a/h*z) ∧ IsSquare (1-a/h*z) ∧
    IsSquare (1+b/h*w) ∧ IsSquare (1-b/h*w)

theorem hyp_unit (T : Triangle) {p : ℕ} [Fact p.Prime] (hn : ¬IsSquare (-1:ZMod p)) :
    (T.h:ZMod p) ≠ 0 := by
  intro zero
  have circ : (T.a:ZMod p)^2+(T.b:ZMod p)^2=0 := by
    simpa [zero] using congrArg (fun z : ℤ => (z:ZMod p)) T.circle
  by_cases bz : (T.b:ZMod p)=0
  · have az : (T.a:ZMod p)=0 := by simpa [bz] using circ
    exact T.primitive p Fact.out ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp az,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp bz⟩
  · apply hn
    refine ⟨(T.a:ZMod p)/T.b,?_⟩
    field_simp [bz]
    linear_combination -circ

theorem prescribed (T S : Triangle) {p e : ℕ} [Fact p.Prime] (hn : ¬IsSquare (-1:ZMod p))
    (eq : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    let z := (S.a:ZMod p)/S.h
    let w := (S.b:ZMod p)/S.h
    let x := (T.a:ZMod p)/T.h
    let y := (T.b:ZMod p)/T.h
    z^2+w^2=1 ∧ IsSquare (1+x*z) ∧ IsSquare (1-x*z) ∧ IsSquare (1+y*w) ∧ IsSquare (1-y*w) := by
  dsimp only
  have ht := hyp_unit T hn
  have hs := hyp_unit S hn
  have eprod : (e:ZMod p)^2=(T.h:ZMod p)*S.h := by exact_mod_cast congrArg (fun n : ℕ => (n:ZMod p)) eq
  have he : (e:ZMod p) ≠ 0 := by intro h; rw [h] at eprod; simp [ht,hs] at eprod
  have castSq {z : ℤ} (hz : PositiveSquare z) : IsSquare ((z:ZMod p)/(e:ZMod p)^2) := by
    obtain ⟨_,r,er⟩ := hz
    refine ⟨(r:ZMod p)/e,?_⟩
    rw [er]; push_cast; ring
  have corner (a b : ℤ) (i j : Fin 3)
      (cell : grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j=(e:ℤ)^2+a*b) :
      IsSquare (1+(a:ZMod p)/T.h*((b:ZMod p)/S.h)) := by
    have q := castSq (cell ▸ sq i j)
    push_cast at q
    have ident : ((e:ZMod p)^2+(a:ZMod p)*b)/(e:ZMod p)^2=1+(a:ZMod p)/T.h*((b:ZMod p)/S.h) := by
      rw [eprod]; field_simp
    rwa [← ident]
  refine ⟨?_,corner _ _ 0 0 (by simp [grid]),?_,
    corner _ _ 0 2 (by simp [grid]),?_⟩
  · have circ := congrArg (fun z : ℤ => (z:ZMod p)) S.circle
    push_cast at circ
    field_simp [hs]
    linear_combination circ
  · simpa only [Int.cast_neg,neg_div,neg_mul,sub_eq_add_neg] using corner (-T.a) S.a 2 2 (by simp [grid,sub_eq_add_neg])
  · simpa only [Int.cast_neg,neg_div,neg_mul,sub_eq_add_neg] using corner (-T.b) S.b 2 0 (by simp [grid,sub_eq_add_neg])

theorem necessary (T S : Triangle) {p e : ℕ} [Fact p.Prime] (hn : ¬IsSquare (-1:ZMod p))
    (eq : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    Pass (p:=p) T.a T.b T.h :=
  ⟨_,_,prescribed T S hn eq sq⟩

#print axioms prescribed

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem no113 : ¬Pass (p:=23) 15 112 113 := by
  unfold Pass IsSquare
  decide +kernel

private theorem no73 : ¬Pass (p:=7) 55 48 73 := by
  unfold Pass IsSquare
  decide +kernel

theorem excluded113 (T S : Triangle) {e : ℕ} (eq : e^2=T.h*S.h)
    (a : (T.a:ZMod 23)=15) (b : (T.b:ZMod 23)=112) (h : (T.h:ZMod 23)=113) :
    ¬∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j) := by
  intro sq
  have hn : ¬IsSquare (-1:ZMod 23) := by unfold IsSquare; decide
  have result := necessary T S hn eq sq
  rw [a,b,h] at result
  exact no113 result

theorem excluded73 (T S : Triangle) {e : ℕ} (eq : e^2=T.h*S.h)
    (a : (T.a:ZMod 7)=55) (b : (T.b:ZMod 7)=48) (h : (T.h:ZMod 7)=73) :
    ¬∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j) := by
  intro sq
  have hn : ¬IsSquare (-1:ZMod 7) := by unfold IsSquare; decide
  have result := necessary T S hn eq sq
  rw [a,b,h] at result
  exact no73 result

#print axioms necessary
#print axioms excluded113
#print axioms excluded73
end MagicSquareCircleLocal
