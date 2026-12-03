import MagicSquareResearch.Rank5544PlacesMixed

/-! Local tangent switching with finite residue certificates. -/
namespace MagicSquareRank5544
open MagicSquareCorner5544

abbrev HilbertMulLeft := ∀ {p : ℕ}, p.Prime → ∀ {x₁ x₂ y : ℤ}, x₁ ≠ 0 → x₂ ≠ 0 → y ≠ 0 →
  hilbertFormula p (x₁*x₂) y = hilbertFormula p x₁ y * hilbertFormula p x₂ y

abbrev HilbertSigns := ∀ (p : ℕ) (x y : ℤ),
  hilbertFormula p x y = 1 ∨ hilbertFormula p x y = -1

def placeMod (p : ℕ) := if p=2 then 16 else p
def readable (p : ℕ) (x : ZMod (placeMod p)) : Bool :=
  if p=2 then x.val % 4 != 0 else x != 0

private theorem valTwoOfTwo {n : ℤ} (h : n%4=2) : vp 2 n=1 := by
  have two : (2:ℤ)^1 ∣ n := by norm_num; omega
  have four : ¬ (2:ℤ)^2 ∣ n := by norm_num; omega
  have a := (padicValInt_dvd_iff (p:=2) 1 n).mp two
  have b := mt (padicValInt_dvd_iff (p:=2) 2 n).mpr four
  change padicValInt 2 n = 1
  omega

private theorem valTwoOdd {n : ℤ} (h : n%2=1) : vp 2 n=0 :=
  padicValInt.eq_zero_of_not_dvd (by change ¬ (2:ℤ) ∣ n; omega)

private theorem dyadicCongr {x y k : ℤ} (hk : vp 2 k=0) (h : x%8=y%8)
    (hy : y%4≠0) : hilbertFormula 2 x k = hilbertFormula 2 y k := by
  have pair : vp 2 x = vp 2 y ∧ (unitPart 2 x-1)/2 % 2 = (unitPart 2 y-1)/2 % 2 := by
    by_cases h2 : y%4=2
    · have xx := valTwoOfTwo (show x%4=2 by omega)
      have yy := valTwoOfTwo h2
      refine ⟨xx.trans yy.symm,?_⟩
      simp only [unitPart,xx,yy,pow_one,Nat.cast_ofNat]
      omega
    · have xx := valTwoOdd (show x%2=1 by omega)
      have yy := valTwoOdd (show y%2=1 by omega)
      refine ⟨xx.trans yy.symm,?_⟩
      simp only [unitPart,xx,yy,pow_zero,Int.ediv_one]
      omega
  let m := (unitPart 2 k-1)/2
  let n := (unitPart 2 k^2-1)/8
  change (if (((unitPart 2 x-1)/2)*m+(vp 2 x:ℤ)*n+(vp 2 k:ℤ)*_)%2=0 then (1:ℤ) else -1)=
    (if (((unitPart 2 y-1)/2)*m+(vp 2 y:ℤ)*n+(vp 2 k:ℤ)*_)%2=0 then 1 else -1)
  rw [hk,pair.1]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  congr 1
  rw [Int.add_emod,Int.mul_emod ((unitPart 2 x-1)/2),pair.2,
    ← Int.mul_emod,← Int.add_emod]

theorem symbol_read {p : ℕ} (hp : p.Prime) {x k : ℤ} (hk : p=2 → vp p k=0)
    {w : ZMod (placeMod p)} (hw : (x:ZMod (placeMod p))=w) (safe : readable p w=true) :
    hilbertFormula p x k = hilbertFormula p (w.val:ℤ) k := by
  subst w
  have pos : 0 < placeMod p := by unfold placeMod; split <;> first | decide | exact hp.pos
  have vn : NeZero (placeMod p) := ⟨pos.ne'⟩
  have ev : (((x:ZMod (placeMod p)).val):ℤ)=x%(placeMod p:ℤ) := by
    rw [ZMod.val_intCast]
  rw [ev]
  by_cases he : p=2
  · subst p
    have read : ((x:ZMod (placeMod 2)).val)%4 ≠ 0 := by simpa [readable] using safe
    change (x:ZMod 16).val%4 ≠ 0 at read
    change (((x:ZMod 16).val):ℤ)=x%16 at ev
    change hilbertFormula 2 x k = hilbertFormula 2 (x%16) k
    apply dyadicCongr (hk rfl) <;> omega
  · have hm : placeMod p=p := if_neg he
    have nzero : x%(p:ℤ) ≠ 0 := by
      intro ez
      have div : (placeMod p:ℤ) ∣ x := by rw [hm]; exact Int.dvd_of_emod_eq_zero ez
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
      simp [readable,he,e] at safe
    rw [hm]
    have vx : vp p x=0 := padicValInt.eq_zero_of_not_dvd (fun hd => nzero (Int.emod_eq_zero_of_dvd hd))
    have vy : vp p (x%(p:ℤ))=0 := padicValInt.eq_zero_of_not_dvd (fun hd => nzero
      (by simpa using Int.emod_eq_zero_of_dvd hd))
    simp only [hilbertFormula,if_neg he,unitPart,vx,vy,pow_zero,Int.ediv_one,Int.emod_emod]

theorem symbol_switch (mul : HilbertMulLeft) (signs : HilbertSigns) {p : ℕ}
    (hp : p.Prime) {L R c D k : ℤ} (eq : L*R=c*D^2) (l : L≠0) (r : R≠0) (kn : k≠0) :
    hilbertFormula p L k = hilbertFormula p c k * hilbertFormula p R k := by
  have nz : c*D^2 ≠ 0 := eq ▸ mul_ne_zero l r
  have ⟨cn,dn⟩ := mul_ne_zero_iff.mp nz
  have d0 : D≠0 := by rintro rfl; simp at dn
  have hh := congrArg (fun x => hilbertFormula p x k) eq
  change hilbertFormula p (L*R) k=hilbertFormula p (c*D^2) k at hh
  rw [mul hp l r kn,mul hp cn dn kn,pow_two,mul hp d0 d0 kn] at hh
  rcases signs p D k with hd|hd <;> rcases signs p R k with hr|hr <;>
    rw [hd,hr] at hh <;> rw [hr] <;> linarith

def polarAt {R : Type*} [CommRing R] (c u : Fin 3 → ℤ) (x : Fin 3 → R) : R :=
  (c 0:R)*u 0*x 0+(c 1:R)*u 1*x 1+(c 2:R)*u 2*x 2

def reflectedAt {R : Type*} [CommRing R] (c u : Fin 3 → ℤ) (x : Fin 3 → R) (j : Fin 3) : R :=
  polarAt c u x-2*(c j:R)*u j*x j

private theorem reflection (c u x : Fin 3 → ℤ) (P : quad c u=0) (Q : quad c x=0) (j : Fin 3) :
    polarAt c u x * reflectedAt c u x j =
      (-(c (j+1))*c (j+2))*(u (j+1)*x (j+2)-u (j+2)*x (j+1))^2 := by
  unfold quad at P Q
  fin_cases j <;> simp [reflectedAt,polarAt,Fin.reduceFinMk,Fin.isValue] <;>
    first | linear_combination (c 1*x 1^2+c 2*x 2^2)*P-c 0*u 0^2*Q
          | linear_combination (c 2*x 2^2+c 0*x 0^2)*P-c 1*u 1^2*Q
          | linear_combination (c 0*x 0^2+c 1*x 1^2)*P-c 2*u 2^2*Q

def chosen (p : ℕ) (c u : Fin 3 → ℤ) (x : Fin 3 → ZMod (placeMod p)) : Fin 3 :=
  if readable p (reflectedAt c u x 0) then 0 else if readable p (reflectedAt c u x 1) then 1 else 2

def localEval (p : ℕ) (k : ℤ) (c u : Fin 3 → ℤ) (x : Fin 3 → ZMod (placeMod p)) : ℤ :=
  if p≠2 ∧ squareUnitTest p k then 1 else
  let L := polarAt c u x
  if readable p L then hilbertFormula p L.val k else
  let j := chosen p c u x
  let R := reflectedAt c u x j
  if readable p R then hilbertFormula p (-(c (j+1))*c (j+2)) k * hilbertFormula p R.val k else 0

theorem localEval_sound (mul : HilbertMulLeft) (signs : HilbertSigns) {p : ℕ}
    (hp : p.Prime) {k : ℤ} (kn : k≠0) (hk : p=2 → vp p k=0) {c u x : Fin 3 → ℤ}
    (P : quad c u=0) (Q : quad c x=0) (l : polarAt c u x≠0) :
    let v := localEval p k c u (fun j => (x j:ZMod (placeMod p)))
    v≠0 → hilbertFormula p (polarAt c u x) k = v := by
  let X (j : Fin 3) := (x j:ZMod (placeMod p))
  change localEval p k c u X ≠ 0 → _ = localEval p k c u X
  simp only [localEval]
  split
  · rename_i h
    intro _
    exact squareUnitSymbol h.1 h.2 _
  split
  · intro _
    apply symbol_read hp hk _ (by assumption)
    simp [polarAt,X]
  split
  · intro _
    let j := chosen p c u X
    have cast : ((reflectedAt c u x j:ℤ):ZMod (placeMod p)) = reflectedAt c u X j := by
      simp [reflectedAt,polarAt,X]
    have safe : readable p (reflectedAt c u X j)=true := by assumption
    have rn : reflectedAt c u x j ≠ 0 := by
      intro ez
      rw [ez,Int.cast_zero] at cast
      rw [← cast] at safe
      by_cases eq : p=2 <;> simp [readable,eq] at safe
    rw [symbol_switch mul signs hp (reflection c u x P Q j) l rn kn,
      symbol_read hp hk cast safe]
  · simp

#print axioms symbol_switch
#print axioms localEval_sound
end MagicSquareRank5544

