
import MagicSquareResearch.WitnessCommonShift

/-! Value pencils with complete line sums, and their conic and cubic projections. -/

namespace MagicSquares.Witness.ValuePencil

abbrev Grid := Fin 3 → Fin 3 → ℚ

def pencil (p q : Grid) (t : ℚ) : Grid :=
  fun i j => p i j+t*(q i j-p i j)

theorem pencil_lines {p q : Grid} {s u : ℚ}
    (hp : FiveRoot.Lines p s) (hq : FiveRoot.Lines q u) (t : ℚ) :
    FiveRoot.Lines (pencil p q t) (s+t*(u-s)) := by
  simp only [FiveRoot.Lines, Fin.sum_univ_three, pencil] at hp hq ⊢
  obtain ⟨pr,pc,pd,pa⟩ := hp
  obtain ⟨qr,qc,qd,qa⟩ := hq
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    linear_combination (1-t)*pr i+t*qr i
  · intro j
    linear_combination (1-t)*pc j+t*qc j
  · linear_combination (1-t)*pd+t*qd
  · linear_combination (1-t)*pa+t*qa

def determinant (a b c d : ℚ) := a*d-b*c

theorem corner_edge_determinant (a b c d : ℚ) :
    determinant (a+b) (a-b) (c+d) (c-d) = -2*determinant a b c d := by
  unfold determinant
  ring

theorem ratio_from_lines (a b c d u v t : ℚ)
    (haa : a+b*t≠0) (hdet : determinant a b c d≠0) :
    (u+v*t)/(a+b*t) =
      (d*u-c*v)/(determinant a b c d) +
        ((a*v-b*u)/(determinant a b c d))*((c+d*t)/(a+b*t)) := by
  let A := a+b*t
  let D := determinant a b c d
  change (u+v*t)/A = (d*u-c*v)/D + ((a*v-b*u)/D)*((c+d*t)/A)
  calc
    (u+v*t)/A = ((u+v*t)*D)/(A*D) := (mul_div_mul_right _ _ hdet).symm
    _ = ((d*u-c*v)*A+(a*v-b*u)*(c+d*t))/(D*A) := by
      rw [mul_comm A D]
      congr 1
      dsimp [A,D,determinant]
      ring
    _ = (d*u-c*v)/D + ((a*v-b*u)/D)*((c+d*t)/A) := by
      rw [add_div, mul_div_mul_right _ _ haa, ← div_mul_div_comm]

theorem conic_second_intersection (A B x y m : ℚ)
    (h : y^2=A+B*x^2) (hm : m^2≠B) :
    let k := 2*(B*x-m*y)/(m^2-B)
    (y+m*k)^2 = A+B*(x+k)^2 := by
  let k := 2*(B*x-m*y)/(m^2-B)
  have hk : (m^2-B)*k=2*(B*x-m*y) := by
    dsimp [k]
    field_simp [sub_ne_zero.mpr hm]
  change (y+m*k)^2 = A+B*(x+k)^2
  apply sub_eq_zero.mp
  calc
    (y+m*k)^2-(A+B*(x+k)^2) =
        (y^2-A-B*x^2)+k*((m^2-B)*k-2*(B*x-m*y)) := by ring
    _ = 0 := by rw [hk]; linear_combination h

theorem cubic_projection (t a b c d e f x y z : ℚ)
    (hx : x^2=a+b*t) (hy : y^2=c+d*t) (hz : z^2=e+f*t) :
    ((b*d*f)*x*y*z)^2 =
      (b*d*f*t+a*d*f)*(b*d*f*t+c*b*f)*(b*d*f*t+e*b*d) := by
  rw [show ((b*d*f)*x*y*z)^2 = (b*d*f)^2*x^2*y^2*z^2 by ring, hx, hy, hz]
  ring

def turn : Grid :=
  ![![42025,360721,139129], ![277729,180625,83521], ![222121,529,319225]]

def flip : Grid :=
  ![![42025,277729,222121], ![360721,180625,529], ![139129,83521,319225]]

def base : Grid := CommonShift.bremnerSeed

theorem base_and_turn :
    FiveRoot.Lines base 541875 ∧ FiveRoot.Lines turn 541875 ∧
    CommonShift.exactSquares base ![![true,true,true], ![false,true,true], ![true,true,false]] ∧
    CommonShift.exactSquares turn ![![true,false,true], ![true,true,true], ![false,true,true]] ∧
    determinant (base 0 0-base 1 1) (base 0 2-base 1 1)
      (turn 0 0-turn 1 1) (turn 0 2-turn 1 1) ≠ 0 := by
  unfold FiveRoot.Lines CommonShift.exactSquares
  decide +kernel

theorem turn_lines (t : ℚ) : FiveRoot.Lines (pencil base turn t) 541875 := by
  have H := pencil_lines base_and_turn.1 base_and_turn.2.1 t
  norm_num at H
  exact H

theorem flip_nonsquare (t : ℚ) : ¬ IsSquare (pencil base flip t 1 0) := by
  change ¬ IsSquare ((360721 : ℚ)+t*(360721-360721))
  rw [sub_self, mul_zero, add_zero]
  decide +kernel


theorem pair_square_of_scaled {s a b : ℚ} (hs : s≠0)
    (ha : IsSquare (s*a)) (hb : IsSquare (s*b)) : IsSquare (a*b) := by
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp ha
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hb
  refine (isSquare_iff_exists_sq _).mpr ⟨x*y/s, ?_⟩
  calc
    a*b = (s*a)*(s*b)/s^2 := by field_simp
    _ = (x*y/s)^2 := by rw [hx,hy,div_pow]; ring

private def turnA : Fin 9 → ℤ :=
  ![139129,83521,319225,360721,180625,529,42025,277729,222121]
private def turnB : Fin 9 → ℤ :=
  ![-97104,277200,-180096,-82992,0,82992,180096,-277200,97104]
private def mixedA : Fin 9 → ℤ :=
  ![23512801,14115049,53949025,60961849,30525625,89401,7102225,46936201,37538449]
private def mixedB : Fin 9 → ℤ :=
  ![291840,8565960,-8857800,-9149640,0,9149640,8857800,-8565960,-291840]

def modCells {p : ℕ} (a b : Fin 9 → ℤ) (u v : ZMod p) (i : Fin 9) : ZMod p :=
  (a i : ZMod p)*v+(b i : ZMod p)*u

def modPairs {p : ℕ} (v : Fin 9 → ZMod p) : Prop :=
  ∀ i j, ∃ r : ZMod p, r^2=v i*v j

instance {p : ℕ} [NeZero p] (v : Fin 9 → ZMod p) : Decidable (modPairs v) :=
  inferInstanceAs (Decidable (∀ i j, ∃ r : ZMod p, r^2=v i*v j))

private theorem mod_scale {p : ℕ} (a b : Fin 9 → ℤ) (k u v : ZMod p)
    (h : modPairs (modCells a b u v)) : modPairs (modCells a b (k*u) (k*v)) := by
  intro i j
  obtain ⟨r, hr⟩ := h i j
  refine ⟨k*r, ?_⟩
  rw [mul_pow, hr]
  simp only [modCells]
  ring

private theorem mod_chart {p : ℕ} [Fact (Nat.Prime p)] (a b : Fin 9 → ℤ)
    (hf : ∀ u : ZMod p, ¬ modPairs (modCells a b u 1)) (hi : ¬ modPairs (modCells a b 1 (0:ZMod p)))
    {u v : ZMod p} (hne : u≠0 ∨ v≠0) : ¬ modPairs (modCells a b u v) := by
  intro h
  by_cases hv : v=0
  · have hu := hne.resolve_right (fun H => H hv)
    have H := mod_scale a b u⁻¹ u v h
    rw [hv, mul_zero, inv_mul_cancel₀ hu] at H
    exact hi H
  · have H := mod_scale a b v⁻¹ u v h
    rw [inv_mul_cancel₀ hv] at H
    exact hf _ H

set_option maxHeartbeats 0 in
theorem turn_mod23 {u v : ZMod 23} (h : u≠0 ∨ v≠0) :
    ¬ modPairs (modCells turnA turnB u v) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply mod_chart turnA turnB ?_ ?_ h <;> decide +kernel

set_option maxHeartbeats 0 in
theorem mixed_mod29 {u v : ZMod 29} (h : u≠0 ∨ v≠0) :
    ¬ modPairs (modCells mixedA mixedB u v) := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  apply mod_chart mixedA mixedB ?_ ?_ h <;> decide +kernel

theorem mod_pairs_of_square_scale {p : ℕ} (a b : Fin 9 → ℤ) (u v : ℤ)
    (s : ℚ) (hs : s≠0) (h : ∀ i, IsSquare (s*(((a i)*v+(b i)*u : ℤ):ℚ))) :
    modPairs (modCells a b (u:ZMod p) (v:ZMod p)) := by
  intro i j
  let I := a i*v+b i*u
  let J := a j*v+b j*u
  have sq : IsSquare (I*J) := by
    apply Rat.isSquare_intCast_iff.mp
    push_cast
    exact pair_square_of_scaled hs (h i) (h j)
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp sq
  refine ⟨(r:ZMod p), ?_⟩
  have H := congrArg (fun z : ℤ => (z:ZMod p)) hr
  simpa [I,J,modCells] using H.symm

theorem turn_homogeneous_obstruction (u v : ℤ)
    (h : (u:ZMod 23)≠0 ∨ (v:ZMod 23)≠0) (s : ℚ) (hs : s≠0) :
    ¬ (∀ i, IsSquare (s*(((turnA i)*v+(turnB i)*u : ℤ):ℚ))) :=
  fun H => turn_mod23 h (mod_pairs_of_square_scale turnA turnB u v s hs H)

theorem mixed_homogeneous_obstruction (u v : ℤ)
    (h : (u:ZMod 29)≠0 ∨ (v:ZMod 29)≠0) (s : ℚ) (hs : s≠0) :
    ¬ (∀ i, IsSquare (s*(((mixedA i)*v+(mixedB i)*u : ℤ):ℚ))) :=
  fun H => mixed_mod29 h (mod_pairs_of_square_scale mixedA mixedB u v s hs H)

def flipT : ℚ := 17947843638465/12638431632974

def flipControl : Grid := fun i j => pencil base flip flipT i j / 180625

theorem flip_control :
    FiveRoot.Lines flipControl 3 ∧ (∀ i j, 0<flipControl i j) ∧ flipControl.Injective2 ∧
    CommonShift.exactSquares flipControl ![![true,true,false], ![false,true,true], ![false,true,false]] ∧
    flipControl 0 0=(33343393/403804825)^2 ∧ flipControl 0 1=(33502087/23753225)^2 ∧
    flipControl 2 1=(2457959/23753225)^2 := by
  unfold FiveRoot.Lines CommonShift.exactSquares Function.Injective2
  decide +kernel

private def withSlope (A m : ℚ) (p : ℚ × ℚ) (x : ℚ) : ℚ × ℚ :=
  let X := m^2-A-p.1-x
  (X, m*(p.1-X)-p.2)

theorem flip_mixed_abscissa :
    let B := (130692663750:ℚ)
    let C := (191101250:ℚ)
    let A := B+C
    let P : ℚ × ℚ := (-100520702500,-17443919396687500)
    let Q : ℚ × ℚ := (-30363062500,-9587140687187500)
    let D := withSlope A ((3*Q.1^2+2*A*Q.1+B*C)/(2*Q.2)) Q Q.1
    let S := withSlope A ((D.2-P.2)/(D.1-P.1)) P D.1
    P.2^2=P.1*(P.1+B)*(P.1+C) ∧ Q.2^2=Q.1*(Q.1+B)*(Q.1+C) ∧
    S.1=(-4)*180625^2*flipControl 0 0 := by
  decide +kernel


private def flatten (g : Grid) : Fin 9 → ℚ :=
  ![g 0 0,g 0 1,g 0 2,g 1 0,g 1 1,g 1 2,g 2 0,g 2 1,g 2 2]

def mixedEndpoint : Grid :=
  let g : Grid := ![![82369,78481,156025], ![179281,105625,31969], ![55225,132769,128881]]
  fun i j => (289/169)*g i j

theorem integer_coefficients :
    (∀ i, (turnA i : ℚ)=flatten base i ∧ (turnB i : ℚ)=flatten turn i-flatten base i) ∧
    (∀ i, (mixedA i : ℚ)=169*flatten base i ∧
      (mixedB i : ℚ)=169*(flatten mixedEndpoint i-flatten base i)) := by
  decide +kernel

theorem flip_scale_obstruction (t s : ℚ) (hs : s≠0) :
    ¬ (IsSquare (s*pencil base flip t 1 0) ∧ IsSquare (s*pencil base flip t 1 1)) := by
  rintro ⟨H,K⟩
  have he := pair_square_of_scaled hs H K
  change IsSquare ((360721+t*(360721-360721))*(180625+t*(180625-180625))) at he
  have he' : IsSquare ((360721 : ℚ)*180625) := by
    simpa only [sub_self,mul_zero,add_zero] using he
  exact (by decide +kernel : ¬ IsSquare ((360721 : ℚ)*180625)) he'

#print axioms integer_coefficients
#print axioms flip_scale_obstruction
#print axioms turn_homogeneous_obstruction
#print axioms mixed_homogeneous_obstruction
#print axioms flip_control
#print axioms flip_mixed_abscissa
#print axioms pencil_lines
#print axioms corner_edge_determinant
#print axioms ratio_from_lines
#print axioms conic_second_intersection
#print axioms cubic_projection
#print axioms base_and_turn
#print axioms turn_lines
#print axioms flip_nonsquare

end MagicSquares.Witness.ValuePencil
