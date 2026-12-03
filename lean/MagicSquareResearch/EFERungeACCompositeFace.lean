import MagicSquareResearch.EFERungeCompositeComponent
import MagicSquareResearch.EFERungeBDFaces
import MagicSquareResearch.EFERungeBDFaceData
import MagicSquareResearch.EFERungeACFibersSplitFace

/-! A/C positive x faces at a split prime divisor of a composite block. -/
namespace ThreePrimeResidual.EFERungeACComposite

open EFEPhaseFibers EFERunge EFERungeBD EFERungeAC
open EFERunge.ACFibers (gaussianSquareTarget)

private def radicand (d s v : Bool) : ℤ :=
  if d then (if s=v then -2 else 2) else (if s then 1 else -1)

private def leading (d s t v : Bool) : ℤ :=
  ((zeroTerms (convert .xPositive (curve d s t v))).map
    fun m => if m.2.2.1=2 then m.1 else 0).sum

private def xValue (d s t v : Bool) : Terms := charts d s t v .xPositive

private def residue (l : ℤ) (P : Terms) : ℤ :=
  (P.map fun m => if m.1.toNat=0 then m.2.2*l^((1+m.2.1).toNat/2) else 0).sum

private theorem unit_zpow {R : Type*} [CommRing R] (y : Rˣ) (n : ℤ) :
    ((y ^ n : Rˣ) : R) = (y:R)^n.toNat * ((y⁻¹:Rˣ):R)^(-n).toNat := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]

private theorem eval_scaled {R : Type*} [CommRing R] (y : Rˣ) {l : ℤ}
    (hy : (y:R)^2=(l:R)) (P : Terms)
    (even : ∀ m ∈ P, m.1.toNat=0 → 0≤1+m.2.1 ∧ (1+m.2.1)%2=0) :
    (y:R)*evaluate (convert .xPositive P) 0 (y:R) (↑y⁻¹:R) = (residue l P:R) := by
  induction P with
  | nil => simp [convert,evaluate,residue]
  | cons m P ih =>
    have hp : ∀ n ∈ P, n.1.toNat=0 → 0≤1+n.2.1 ∧ (1+n.2.1)%2=0 :=
      fun n hn => even n (by simp [hn])
    let u : R := y
    let ui : R := ↑y⁻¹
    change u*((m.2.2:R)*0^m.1.toNat*u^m.2.1.toNat*ui^(-m.2.1).toNat +
      evaluate (convert .xPositive P) 0 u ui) =
      ((if m.1.toNat=0 then m.2.2*l^((1+m.2.1).toNat/2) else 0) + residue l P:ℤ)
    rw [mul_add,ih hp,Int.cast_add]
    by_cases h : m.1.toNat=0
    · obtain ⟨nonneg,parity⟩ := even m (by simp) h
      rw [h,if_pos rfl,pow_zero,mul_one,Int.cast_mul,Int.cast_pow]
      have exp : 1+m.2.1 = (2*((1+m.2.1).toNat/2):ℕ) := by omega
      have prod : u*(u^m.2.1.toNat*ui^(-m.2.1).toNat) = (l:R)^((1+m.2.1).toNat/2) := by
        change (y:R)*((y:R)^m.2.1.toNat*((y⁻¹:Rˣ):R)^(-m.2.1).toNat) = _
        calc
          _ = (↑(y*y^m.2.1):R) := by rw [Units.val_mul,unit_zpow]
          _ = (↑(y^(1+m.2.1)):R) := by rw [zpow_one_add]
          _ = _ := by
            nth_rw 1 [exp]
            rw [zpow_natCast,pow_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hy]
      calc
        u*((m.2.2:R)*u^m.2.1.toNat*ui^(-m.2.1).toNat) + (residue l P:R) =
            (m.2.2:R)*(u*(u^m.2.1.toNat*ui^(-m.2.1).toNat)) + (residue l P:R) := by ring
        _ = _ := by rw [prod]
    · simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem face_data (d s t v : Bool) :
    (∀ m ∈ curve d s t v, allowed .xPositive m) ∧
    inBox (convert .xPositive (curve d s t v)) 16 ∧
    inBox (convert .xPositive (xValue d s t v)) 16 ∧
    (leading d s t v = 1 ∨ leading d s t v = -1) ∧
    zeroTerms (convert .xPositive (curve d s t v)) =
      [(-radicand d s v*leading d s t v,0,0,0),(leading d s t v,0,2,0)] ∧
    (∀ m ∈ xValue d s t v, m.1.toNat=0 → 0≤1+m.2.1 ∧ (1+m.2.1)%2=0) ∧
    radicand d s v * gaussianSquareTarget d s v = (residue (radicand d s v) (xValue d s t v))^2 := by
  unfold inBox
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

/-- The order-p² component forces the same square as at a prime norm. -/
theorem square_at_component (d s t v : Bool) {p : ℕ} (hp : p.Prime) (po : p%2=1)
    {a c z : G} (ag : 1<normZ a) (cg : 1<normZ c)
    (P : Component p a) (cop : p.Coprime (normZ c).natAbs)
    (Fzero : eval (phase a) (phase c) (curve d s t v)=0)
    (Hvalue : eval (phase a) (phase c) (small d s t v)=emb z) :
    (P.f z)^2 = (gaussianSquareTarget d s v:ZMod (p^2)) := by
  have px := EFEComposite.phase_ne_zero ag
  have py := EFEComposite.phase_ne_zero cg
  have chart_value : eval (phase a) (phase c) (xValue d s t v) = emb z := by
    simpa [xValue,charts,eval_normalize,eval_multiply _ _ px py,Fzero] using Hvalue
  obtain ⟨fs,fb,hb,head,shape,even,value⟩ := face_data d s t v
  obtain ⟨y, applyReduction⟩ := reduction_of_norm_unit
    (EFEComposite.nonzero_of_norm_gt ag) (EFEComposite.nonzero_of_norm_gt cg) P
    (units_at_coprime_norm P.f cop)
  have fz : evaluate (convert .xPositive (curve d s t v)) (phase a) (phase c) (phase c)⁻¹ = emb 0 := by
    simpa only [chartEval,map_zero] using
      (convert_eval .xPositive (phase a) (phase c) _ fs).symm.trans Fzero
  have hz : evaluate (convert .xPositive (xValue d s t v)) (phase a) (phase c) (phase c)⁻¹ = emb z :=
    (convert_eval .xPositive (phase a) (phase c) _ (support d s t v .xPositive)).symm.trans chart_value
  have F := applyReduction _ 16 fb 0 fz
  have H := applyReduction _ 16 hb z hz
  rw [←eval_zeroTerms,shape,map_zero] at F
  have Y : (y:ZMod (p^2))^2 = (radicand d s v:ZMod (p^2)) := by
    rcases head with e|e
    · simp [evaluate,e] at F
      linear_combination F
    · simp [evaluate,e] at F
      linear_combination -F
  have eq := (congrArg (fun w : ZMod (p^2) => (y:ZMod (p^2))*w) H).symm.trans
    (eval_scaled y Y _ even)
  have square := congrArg (fun w : ZMod (p^2) => w^2) eq
  rw [mul_pow,Y] at square
  have scalar := congrArg (fun w : ℤ => (w : ZMod (p^2))) value
  simp only [Int.cast_mul,Int.cast_pow] at scalar
  have unit : IsUnit (radicand d s v:ZMod (p^2)) := by
    have two := EFEExceptional.two_unit hp po
    cases d <;> cases s <;> cases v <;> simp [radicand,two]
  exact unit.mul_right_inj.mp (square.trans scalar.symm)

#print axioms square_at_component
end ThreePrimeResidual.EFERungeACComposite
