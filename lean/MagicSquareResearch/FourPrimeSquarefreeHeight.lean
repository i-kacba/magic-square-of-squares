import MagicSquareResearch.ThreePrimeBinaryPhysical

/-! Simultaneous content of all four opposite pairs, following Schwarz's four-offset bound. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter

private theorem midpoint {u v t x y z E : ℤ}
    (U : u^2+x^2=E^2) (V : v^2+y^2=E^2) (T : t^2+z^2=E^2)
    (re : u+v=2*t) (im : x+y=2*z) : x=y := by
  have H : (u-v)^2+(x-y)^2=0 := calc
    _ = 2*(u^2+x^2)+2*(v^2+y^2)-((u+v)^2+(x+y)^2) := by ring
    _ = 0 := by rw [re,im,U,V]; linear_combination -4*T
  nlinarith [sq_nonneg (u-v),sq_nonneg (x-y)]

/-- A common primitive divisor of four equally long signed Gaussian points
has norm strictly less than their length. Both edge equations enter here. -/
private theorem four_points {Z : Fin 4 → G} {D : G} {E x y : ℤ}
    (P : EFEComposite.Primitive D) (pos : 0<E) (N : ∀ j, normZ (Z j)=E^2)
    (O : ∀ j, Odd (Z j).re) (nz : ∀ j, (Z j).im ≠ 0)
    (sep : |(Z 2).im| ≠ |(Z 3).im|) (I : ∀ j, (Z j).im=directions x y j)
    (divides : ∀ j, D∣Z j) : normZ D < E := by
  let m := (Z 2).re-(Z 0).re-(Z 1).re
  let n := (Z 3).re-(Z 0).re+(Z 1).re
  have eqm : Z 2-Z 0-Z 1=(m:G) := by
    ext <;> simp [m,Zsqrtd.re_sub,Zsqrtd.im_sub,I,directions]
  have eqn : Z 3-Z 0+Z 1=(n:G) := by
    ext <;> simp [n,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,I,directions]
  obtain ⟨k,K⟩ := primitive_norm_dvd_integer P (h:=m)
    (eqm ▸ dvd_sub (dvd_sub (divides 2) (divides 0)) (divides 1))
  obtain ⟨l,L⟩ := primitive_norm_dvd_integer P (h:=n)
    (eqn ▸ dvd_add (dvd_sub (divides 3) (divides 0)) (divides 1))
  have circ j : (Z j).re^2+(Z j).im^2=E^2 := N j
  have cap j : -E<(Z j).re ∧ (Z j).re<E := by
    have := circ j
    constructor <;> nlinarith [sq_pos_of_ne_zero (nz j)]
  have oddm : Odd m := by
    obtain ⟨a,A⟩ := O 0; obtain ⟨b,B⟩ := O 1; obtain ⟨c,C⟩ := O 2
    exact ⟨c-a-b-1,by dsimp [m]; omega⟩
  have oddn : Odd n := by
    obtain ⟨a,A⟩ := O 0; obtain ⟨b,B⟩ := O 1; obtain ⟨c,C⟩ := O 3
    exact ⟨c-a+b,by dsimp [n]; omega⟩
  by_contra! large
  have sign (v k : ℤ) (bound : -3*E<v ∧ v<3*E) (odd : Odd v) (eq : v=normZ D*k) :
      k=1 ∨ k= -1 := by
    have ko := (Int.odd_mul.mp (eq ▸ odd)).2
    have gt : -3<k := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h (show 0≤normZ D by omega)
      linarith
    have lt : k<3 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h (show 0≤normZ D by omega)
      linarith
    obtain ⟨b,bh⟩ := ko
    omega
  have h0 := cap 0; have h1 := cap 1; have h2 := cap 2; have h3 := cap 3
  have sk := sign m k (by dsimp [m]; omega) oddm K
  have sl := sign n l (by dsimp [n]; omega) oddn L
  have same : m=n ∨ m= -n := by rcases sk with rfl|rfl <;> rcases sl with rfl|rfl <;> simp_all
  have i0 := I 0; have i1 := I 1; have i2 := I 2; have i3 := I 3
  change (Z 0).im=x at i0
  change (Z 1).im=y at i1
  change (Z 2).im=x+y at i2
  change (Z 3).im=x-y at i3
  rcases same with eq|eq
  · have opposite : (Z 2).im= -(Z 3).im := midpoint (circ 2)
      (u:=(Z 2).re) (v:= -(Z 3).re) (by simpa only [neg_sq] using circ 3)
      (circ 1) (by dsimp [m,n] at eq; omega) (by omega)
    exact sep (abs_eq_abs.mpr (Or.inr opposite))
  · have equal : (Z 2).im=(Z 3).im := midpoint (circ 2) (circ 3) (circ 0)
      (by dsimp [m,n] at eq; omega) (by omega)
    exact sep (congrArg abs equal)

/-- The four words may be conjugated independently. The divisor is taken
before squaring and has norm strictly smaller than the center root. -/
theorem four_word_bound {W : Fin 4 → G} {g : G} {e : ℕ} {x y : ℤ}
    (P : EFEComposite.Primitive g) (og : Odd (normZ g)) (pos : 0<e) (od : Odd (e:ℤ))
    (N : ∀ j, normZ (W j)=(e:ℤ)^2) (S : ∀ j, |offset (W j)|=|directions x y j|)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (D : ∀ j, g∣W j ∨ g∣star (W j)) : normZ g < (e:ℤ) := by
  have fit : Fits W x y := ⟨Or.inl ⟨S 0,S 1⟩,Or.inl ⟨S 2,S 3⟩⟩
  obtain ⟨nz,inj⟩ := MagicNumbers.magnitudes_of_fits distinct fit
  have oriented j : ∃ v : G, g∣v ∧ normZ v=(e:ℤ)^2 ∧ |offset v|=|directions x y j| := by
    rcases D j with d|d
    · exact ⟨W j,d,N j,S j⟩
    · exact ⟨star (W j),d,(normZ_star _).trans (N j),by simpa [offset,←star_pow,Zsqrtd.im_star] using S j⟩
  have chosen j : ∃ Z : G, g^2∣Z ∧ normZ Z=((e:ℤ)^2)^2 ∧ Odd Z.re ∧ Z.im=directions x y j := by
    obtain ⟨v,d,n,eq⟩ := oriented j
    have odd : Odd (v^2).re := by
      obtain ⟨l,L⟩ := (show Odd ((e:ℤ)^2) from od.pow)
      refine ⟨l-v.im^2,?_⟩
      change v.re^2+v.im^2=(e:ℤ)^2 at n
      simp only [pow_two,Zsqrtd.re_mul] at *
      linarith
    have div := pow_dvd_pow_of_dvd d 2
    have n2 : normZ (v^2)=((e:ℤ)^2)^2 := by rw [normZ_pow,n]
    rcases abs_eq_abs.mp eq with eq|eq
    · exact ⟨v^2,div,n2,odd,eq⟩
    · exact ⟨-(v^2),dvd_neg.mpr div,by simpa [normZ] using n2,by simpa using odd,
        by simpa [offset,neg_eq_iff_eq_neg] using eq⟩
  choose Z D' N' O I using chosen
  have mag j : |(Z j).im|=|offset (W j)| := (congrArg abs (I j)).trans (S j).symm
  have z j : (Z j).im≠0 := fun h => nz j (abs_eq_zero.mp ((mag j).symm.trans (by simp [h])))
  have ne : |(Z 2).im|≠|(Z 3).im| := fun eq => (by decide : (2:Fin 4)≠3)
    (inj ((mag 2).symm.trans (eq.trans (mag 3))))
  have E := four_points (EFEComposite.primitive_pow P og 2) (sq_pos_of_pos (by exact_mod_cast pos))
    N' O z ne I D'
  rw [normZ_pow] at E
  nlinarith [sq_nonneg (normZ g-(e:ℤ))]

#print axioms four_word_bound
end ThreePrimeResidual.Physical.Binary.FourPrime
