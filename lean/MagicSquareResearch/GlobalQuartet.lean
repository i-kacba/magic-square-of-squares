import MagicSquareResearch.GlobalQuartetDescent
import MagicSquareResearch.Offsets
import MagicSquareResearch.SupportTorus

/-! Excluding every signed product relation involving the four Gaussian phases once each. -/

namespace GlobalQuartet

/-- On the rational unit circle the conic 5R²-1=q² meets only the real axis. -/
theorem circle_discriminant {R S q : ℚ} (h : R^2+S^2=1) (hq : q^2=5*R^2-1) :
    S=0 := by
  by_contra hn
  have H : S^2 = 1-R^2 := by linarith
  have discr : (1+R)^4-3*(1+R)^2*S^2+S^4 = ((1+R)*q)^2 := by
    rw [show S^4=(S^2)^2 by ring,H,mul_pow,hq]
    ring
  have k := quartic_zero (k:=(1+R)/S) (w:=(1+R)*q/S^2) (by
    field_simp
    linear_combination -discr)
  have hr := (div_eq_zero_iff.mp k).resolve_right hn
  have r : R= -1 := by linarith
  rw [r] at h
  nlinarith [sq_pos_of_ne_zero hn]

private theorem pair_identities {a b X Y : ℚ}
    (hx : X^2+a^2=1) (hy : Y^2+b^2=1) :
    let R := X*Y-a*b
    let S := X*b+Y*a
    R^2+S^2=1 ∧ a^2+2*R*a*b+b^2=1-R^2 := by
  dsimp only
  have norm : (X*Y-a*b)^2+(X*b+Y*a)^2=1 := by
    rw [show (X*Y-a*b)^2+(X*b+Y*a)^2=(X^2+a^2)*(Y^2+b^2) by ring,hx,hy,one_mul]
  refine ⟨norm,?_⟩
  linear_combination norm - b^2 * hx - a^2 * hy

private theorem product_ne {a b X Y Z W : ℚ} (hb : b ≠ 0) (hn : a≠b) (ho : a≠ -b)
    (hx : X^2+a^2=1) (hy : Y^2+b^2=1)
    (hz : Z^2+(a+b)^2=1) (hw : W^2+(a-b)^2=1) :
    X*Y-a*b ≠ Z*W-(a+b)*(a-b) := by
  intro eq
  let R := X*Y-a*b
  let S := X*b+Y*a
  obtain ⟨circle,first⟩ := pair_identities hx hy
  change R^2+S^2=1 at circle
  change a^2+2*R*a*b+b^2=1-R^2 at first
  have second := (pair_identities hz hw).2
  change (a+b)^2+2*(Z*W-(a+b)*(a-b))*(a+b)*(a-b)+(a-b)^2=1-(Z*W-(a+b)*(a-b))^2 at second
  rw [← eq] at second
  change (a+b)^2+2*R*(a+b)*(a-b)+(a-b)^2=1-R^2 at second
  have quad : (1+2*R)*a^2-2*R*a*b+(1-2*R)*b^2=0 := by linear_combination second-first
  have disc : (((1+2*R)*a-R*b)/b)^2=5*R^2-1 := by
    field_simp
    linear_combination (1+2*R)*quad
  have hs := circle_discriminant circle disc
  have prod : (R-1)*(R+1)=0 := by rw [hs] at circle; nlinarith only [circle]
  rcases mul_eq_zero.mp prod with r | r
  · have H : R=1 := by linarith
    rw [H] at first
    exact ho (by nlinarith only [first,sq_pos_of_ne_zero (show a+b≠0 by exact fun e => ho (by linarith))])
  · have H : R= -1 := by linarith
    rw [H] at first
    exact hn (by nlinarith only [first,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)])

/-- For any signs of the real coordinates, the two real parts of the
Gaussian products cannot agree up to sign. Conjugating and negating a
phase reverses its real coordinate while preserving its imaginary offset. -/
theorem signed_products_distinct {a b X Y Z W : ℚ} (ha : a≠0) (hb : b≠0)
    (hn : a≠b) (ho : a≠ -b) (hx : X^2+a^2=1) (hy : Y^2+b^2=1)
    (hz : Z^2+(a+b)^2=1) (hw : W^2+(a-b)^2=1) :
    |X*Y-a*b| ≠ |Z*W-(a+b)*(a-b)| := by
  intro h
  rcases abs_eq_abs.mp h with h | h
  · exact product_ne hb hn ho hx hy hz hw h
  · have H := product_ne (a:=b) (b:=a) (X:=Y) (Y:=X) (Z:=Z) (W:= -W) ha
      (Ne.symm hn) (by intro eq; apply ho; linarith) hy hx
      (by rw [add_comm b]; exact hz) (by linear_combination hw)
    exact H (by linear_combination h)

open MagicSquareCenter

/-- For an official witness, the four real parts exist at its own center and
the obstruction holds simultaneously for every orientation at that center. -/
theorem official_implies_separated_products
    (h : type_of% @MagicSquares.exists_magic_square_squares) :
    ∃ (e : ℕ) (a b : ℤ), 0<e ∧ (∀ j, Offset e |directions a b j|) ∧
      let u := (a:ℚ)/(e:ℚ)^2
      let v := (b:ℚ)/(e:ℚ)^2
      (∃ X Y Z W : ℚ, X^2+u^2=1 ∧ Y^2+v^2=1 ∧ Z^2+(u+v)^2=1 ∧ W^2+(u-v)^2=1) ∧
      (∀ X Y Z W : ℚ, X^2+u^2=1 → Y^2+v^2=1 → Z^2+(u+v)^2=1 → W^2+(u-v)^2=1 →
        |X*Y-u*v| ≠ |Z*W-(u+v)*(u-v)|) := by
  obtain ⟨e,a,b,he,_,hd⟩ := official_iff_offsets.mp h
  have E : (e:ℚ)≠0 := by exact_mod_cast he.ne'
  have nz (j : Fin 4) : directions a b j ≠ 0 := abs_pos.mp (hd j).1
  have nA : (a:ℚ)≠0 := by exact_mod_cast (show a≠0 from nz 0)
  have nB : (b:ℚ)≠0 := by exact_mod_cast (show b≠0 from nz 1)
  have nC : (a:ℚ)+(b:ℚ)≠0 := by exact_mod_cast (show a+b≠0 from nz 2)
  have nD : (a:ℚ)-(b:ℚ)≠0 := by exact_mod_cast (show a-b≠0 from nz 3)
  have leg (d : ℤ) (off : Offset e |d|) : ∃ X : ℚ, X^2+((d:ℚ)/(e:ℚ)^2)^2=1 := by
    obtain ⟨_,⟨_,m,hm⟩,⟨_,n,hn⟩⟩ := off
    have H := MagicSquareSupportTorus.normalized_pair_norm (e:=(e:ℚ)) (d:=(|d|:ℤ))
      (rplus:=(n:ℚ)) (rminus:=(m:ℚ)) E (by exact_mod_cast hn.symm) (by exact_mod_cast hm.symm)
    refine ⟨(n:ℚ)*m/(e:ℚ)^2,?_⟩
    simpa only [Int.cast_abs,div_pow,sq_abs] using H
  obtain ⟨X,hX⟩ := leg a (hd 0)
  obtain ⟨Y,hY⟩ := leg b (hd 1)
  obtain ⟨Z,hZ⟩ := leg (a+b) (hd 2)
  obtain ⟨W,hW⟩ := leg (a-b) (hd 3)
  rw [Int.cast_add,add_div] at hZ
  rw [Int.cast_sub,sub_div] at hW
  refine ⟨e,a,b,he,hd,⟨_,_,_,_,hX,hY,hZ,hW⟩,?_⟩
  intro X Y Z W hx hy hz hw
  apply signed_products_distinct (div_ne_zero nA (pow_ne_zero _ E)) (div_ne_zero nB (pow_ne_zero _ E))
    _ _ hx hy hz hw
  · intro eq
    exact nD (by rw [div_left_inj' (pow_ne_zero 2 E)] at eq; rw [eq,sub_self])
  · intro eq
    exact nC (by rw [← neg_div,div_left_inj' (pow_ne_zero 2 E)] at eq; rw [eq,neg_add_cancel])

#print axioms circle_discriminant
#print axioms signed_products_distinct
#print axioms official_implies_separated_products

end GlobalQuartet
