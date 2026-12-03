import MagicSquareResearch.WitnessCenterFirst

/-! Arithmetic and branch-point checks for the pencil through Bremner's grid. -/

namespace MagicSquares.Witness.BremnerPencil
open MagicSquareCenter
open CenterFirst (addAffine)

def seedGrid : Fin 3 → Fin 3 → ℤ :=
  ![![139129,83521,319225], ![360721,180625,529], ![42025,277729,222121]]

theorem seed_certificate :
    180625=(425:ℤ)^2 ∧
    (∀ i j, seedGrid i j=grid 180625 (-41496) 138600 i j) ∧
    Lines seedGrid 541875 ∧ Function.Injective2 seedGrid ∧
    (∀ i j, 0<seedGrid i j) ∧
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p => IsSquare (seedGrid p.1 p.2 : ℚ))).card=7 ∧
    ¬ IsSquare (seedGrid 1 0 : ℚ) ∧ ¬ IsSquare (seedGrid 2 2 : ℚ) ∧
    (138600:ℚ)/180625=5544/7225 := by
  unfold seedGrid grid Lines Function.Injective2
  decide +kernel

private def base : Fin 6 → ℚ := ![139129,319225,42025,277729,83521,529]
private def gx : Fin 6 → ℚ := ![1,0,0,1,-1,1]
private def gy : Fin 6 → ℚ := ![0,1,-1,1,-1,-1]
private def a (i : Fin 6) : ℚ := gx i/base i
private def b (i : Fin 6) : ℚ := gy i/base i
private def coeff (s : ℚ) (i : Fin 6) : ℚ := a i+b i*s

private def rank (f : Fin 6 → ℚ) : ℕ :=
  ((Finset.univ.image f).erase 0).card

private def minimalSlope (s : ℚ) : Prop :=
  s=0 ∨ s= -1 ∨ s=42025/41496 ∨ s=138600/139129

/-- Arithmetic for all possible finite zeros, mergers, and the vertical direction. -/
theorem exceptional_rank_data :
    rank b=5 ∧
    (∀ i : Fin 6, 4≤rank (coeff (-a i/b i))) ∧
    (∀ i j : Fin 6, 4≤rank (coeff ((a j-a i)/(b i-b j)))) ∧
    (∀ i : Fin 6, rank (coeff (-a i/b i))=4 ↔ minimalSlope (-a i/b i)) ∧
    (∀ i j : Fin 6, rank (coeff ((a j-a i)/(b i-b j)))=4 ↔
      minimalSlope ((a j-a i)/(b i-b j))) ∧
    (∀ i j : Fin 6, i=j ∨ a i≠a j ∨ b i≠b j) ∧
    (∀ i : Fin 6, a i≠0 ∨ b i≠0) ∧
    rank (coeff (138600/139129))=4 := by
  unfold rank minimalSlope coeff a b gx gy base
  decide +kernel

theorem cubic_cover {c₁ c₂ c₃ k₁ k₂ k₃ t u v w : ℚ}
    (hu : u^2=c₁+k₁*t) (hv : v^2=c₂+k₂*t) (hw : w^2=c₃+k₃*t) :
    let K := k₁*k₂*k₃
    let X := K*t
    (K*u*v*w)^2=(X+k₂*k₃*c₁)*(X+k₁*k₃*c₂)*(X+k₁*k₂*c₃) := by
  dsimp only
  simp only [mul_pow]
  rw [hu,hv,hw]
  ring

def newGrid : Fin 3 → Fin 3 → ℤ :=
  ![![127833557758583073016351079209,99236341315428109508911441,254987655436119070514912611225],
    ![254794247522875188045485732641,127640149845339190546924200625,486052167803193048362668609],
    ![292644254559310578935790025,255181063349362952984339489809,127446741932095308077497322041]]

theorem new_control :
    let t : ℚ := 212154902610708329340432/706658269039940155277089
    let k₁ : ℚ := -138600
    let k₂ : ℚ := -277729
    let k₃ : ℚ := 529
    let K := k₁*k₂*k₃
    let f₁ := k₂*k₃*42025
    let f₂ := k₁*k₃*83521
    let f₃ := k₁*k₂*529
    let a := f₁+f₂+f₃
    let b := f₁*f₂+f₁*f₃+f₂*f₃
    let P : ℚ × ℚ := (0,K*205*289*23)
    let Q := addAffine a b P (addAffine a b P P)
    let e : ℤ := 357267616564025
    let A := newGrid 0 0-e^2
    let B := newGrid 0 2-e^2
    P.2^2=f₁*f₂*f₃ ∧ Q.1=K*t ∧
    t.den=706658269039940155277089 ∧ 0<t ∧ t<1 ∧
    0 < -41496+139129*t ∧ -41496+139129*t<41496 ∧
    (A:ℚ)/(e:ℚ)^2=(-41496+139129*t)/180625 ∧
    (B:ℚ)/(e:ℚ)^2=(138600+138600*t)/180625 ∧
    (∀ i j, newGrid i j=grid (e^2) A B i j) ∧
    Lines newGrid 382920449536017571640772601875 ∧ Function.Injective2 newGrid ∧
    (∀ i j, 0<newGrid i j) ∧
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p => IsSquare (newGrid p.1 p.2 : ℚ))).card=6 ∧
    ¬ IsSquare (newGrid 1 0 : ℚ) ∧ ¬ IsSquare (newGrid 2 2 : ℚ) := by
  unfold addAffine newGrid grid Lines Function.Injective2
  decide +kernel

#print axioms seed_certificate
#print axioms exceptional_rank_data
#print axioms cubic_cover
#print axioms new_control

end MagicSquares.Witness.BremnerPencil
