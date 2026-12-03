import MagicSquareResearch.EdgeFinitePoleFactorsPadic

/-! The three signed tests have one common unit square class on each finite disk. -/
namespace MagicSquares.Witness.EdgeSieve

def finitePhysicalClass {K : Type*} [Ring K] (j : Fin 3) : K :=
  ![105,385,1785] j

private def finitePhysicalScale (j : Fin 3) : ℕ := ![3927,2040,9240] j

private def finiteNumerator {K : Type*} [CommRing K] (t : K) (i : Fin 3) : K :=
  ![t^2-247401,(t+51)^2+244800,(t+4851)^2-23284800] i

private def finiteLeadingSign {K : Type*} [Ring K] (j i : Fin 3) : K :=
  (![![-1,1,1],![-1,1,-1],![1,1,-1]] j) i

private def finiteWeight {K : Type*} [Ring K] (i : Fin 3) : K := ![1,2,2] i

def finiteScaledTest {K : Type*} [CommRing K] (x Y t s : K) (i : Fin 3) : K :=
  ![50,26,74] i*(finiteWeight i*x*Y)^2 + finiteWeight i*s*Y*finiteNumerator t i

theorem finite_full_unit {p n k : ℕ} [Fact p.Prime] (h : (39270 : ZMod p) ≠ 0)
    (hn : n ∣ 39270^k) : (n : ZMod p) ≠ 0 := by
  intro e
  have dv := ((ZMod.natCast_eq_zero_iff n p).mp e).trans hn
  have hz := (ZMod.natCast_eq_zero_iff (39270^k) p).mpr dv
  exact pow_ne_zero k h (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz)

private theorem finite_leading_identity {K : Type*} [CommRing K] (j i : Fin 3) :
    (6545:K)*finiteNumerator (finitePole j) i =
      finiteLeadingSign j i * finitePhysicalClass j * (↑(finitePhysicalScale j) : K)^2 := by
  fin_cases j <;> fin_cases i <;>
    norm_num [finiteNumerator,finitePole,finiteLeadingSign,finitePhysicalClass,finitePhysicalScale]

private theorem finite_signed_scaling {K : Type*} [Field K] [NeZero (2:K)] {x Y t s : K}
    (hx : x ≠ 0) (hY : Y ≠ 0) (i : Fin 3) :
    finiteScaledTest x Y t s i =
      (finiteWeight i*x*Y)^2 * signedEdgeTest t (x^2*Y) s i := by
  fin_cases i <;> simp [finiteScaledTest,finiteWeight,finiteNumerator,signedEdgeTest] <;>
    field_simp [hx,hY]

private theorem finite_mul_square_iff {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (sq : IsSquare a) : IsSquare (a*b) ↔ IsSquare b := by
  refine ⟨?_,sq.mul⟩
  intro q
  have r := q.div sq
  rwa [mul_div_cancel_left₀ _ ha] at r

private theorem map_finite_scaled {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x Y T s : K) (i : Fin 3) :
    f (finiteScaledTest x Y T s i)=finiteScaledTest (f x) (f Y) (f T) (f s) i := by
  fin_cases i <;> simp [finiteScaledTest,finiteWeight,finiteNumerator,map_ofNat]

private theorem map_finite_abscissa {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : K) (j : Fin 3) :
    f (finitePoleAbscissa j x)=finitePoleAbscissa j (f x) := by
  fin_cases j <;> simp [finitePoleAbscissa,map_ofNat]

private theorem map_finite_ordinate {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (b c : K) :
    f (6545*(b*c)^2)=6545*(f b*f c)^2 := by simp [map_ofNat]

section Padic
variable {p : ℕ} [Fact p.Prime]
local notation "red" => PadicInt.toZMod (p := p)

private theorem finite_int_square_iff {x : ℤ_[p]} :
    IsSquare x ↔ IsSquare (x:ℚ_[p]) := by
  constructor
  · exact fun h => h.map PadicInt.Coe.ringHom
  · intro h
    obtain ⟨r,hr⟩ := h.exists_sq
    have hnorm : ‖r‖^2 ≤ 1 := by
      rw [← norm_pow,← hr]
      exact PadicInt.norm_le_one x
    have hbound : ‖r‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg r) zero_le_one).mp (by simpa using hnorm)
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨⟨r,hbound⟩,Subtype.ext hr⟩

private theorem finite_scaled_test_iff (j i : Fin 3) (hgood : (39270:ZMod p) ≠ 0)
    (h8 : p%8=1) {x b c s : ℤ_[p]} (hx : red x=0) (hb : red b ≠ 0) (hc : red c ≠ 0)
    (hs : s=1 ∨ s= -1) :
    IsSquare (finiteScaledTest x (6545*(b*c)^2) (finitePoleAbscissa j x) s i) ↔
      IsSquare (finitePhysicalClass (K := ZMod p) j) := by
  have h2 : (2:ZMod p) ≠ 0 := finite_full_unit (k := 1) hgood (by decide)
  have sn : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have s2 : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8)
  have es : IsSquare (red s) ∧ red s ≠ 0 := by
    rcases hs with e | e
    · simp [e]
    · simpa [e] using sn
  have ew : IsSquare (finiteWeight (K := ZMod p) i) ∧ finiteWeight (K := ZMod p) i ≠ 0 := by
    fin_cases i
    · simp [finiteWeight]
    · exact ⟨s2,h2⟩
    · exact ⟨s2,h2⟩
  have el : IsSquare (finiteLeadingSign (K := ZMod p) j i) ∧
      finiteLeadingSign (K := ZMod p) j i ≠ 0 := by
    fin_cases j <;> fin_cases i <;> simp [finiteLeadingSign,sn]
  have hscale : (finitePhysicalScale j : ZMod p) ≠ 0 :=
    finite_full_unit (k := 4) hgood (by fin_cases j <;> decide)
  have hclass : finitePhysicalClass (K := ZMod p) j ≠ 0 := by
    fin_cases j
    · exact finite_full_unit (n := 105) (k := 1) hgood (by decide)
    · exact finite_full_unit (n := 385) (k := 1) hgood (by decide)
    · exact finite_full_unit (n := 1785) (k := 1) hgood (by decide)
  let m : ZMod p := finiteWeight i*red s*finiteLeadingSign j i*((finitePhysicalScale j : ZMod p)*(red b*red c))^2
  have m0 : m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ew.2 es.2) el.2)
    (pow_ne_zero _ (mul_ne_zero hscale (mul_ne_zero hb hc)))
  have ms : IsSquare m := ((ew.1.mul es.1).mul el.1).mul (IsSquare.sq _)
  let T := finitePoleAbscissa j x
  let Y : ℤ_[p] := 6545*(b*c)^2
  have eT : red T=finitePole j := by
    fin_cases j <;> simp [T,finitePoleAbscissa,finitePole,hx,map_ofNat]
  have eY : red Y=6545*(red b*red c)^2 := by simp [Y,map_ofNat]
  have lead :
      red (finiteScaledTest x Y T s i) = finiteWeight i*red s*red Y*finiteNumerator (finitePole j) i := by
    fin_cases i <;> simp [finiteScaledTest,finiteWeight,finiteNumerator,hx,eT,map_ofNat]
  have er : red (finiteScaledTest x Y T s i)=m*finitePhysicalClass j := by
    rw [lead,eY]
    calc
      _ = finiteWeight i*red s*(red b*red c)^2*(6545*finiteNumerator (finitePole j) i) := by ring
      _ = _ := by rw [finite_leading_identity]; dsimp [m]; ring
  exact (edge_unit_square_iff h2 (by rw [er]; exact mul_ne_zero m0 hclass)).trans
    (by rw [er]; exact finite_mul_square_iff m0 ms)

/-- At every nonzero point in a good finite disk, each signed test is
equivalent to the same explicit residue square class. -/
theorem signed_edge_finite_pole_iff (j i : Fin 3) (hgood : (39270:ZMod p) ≠ 0)
    (h8 : p%8=1) {x b c s : ℤ_[p]} (hx : red x=0) (hx0 : x ≠ 0)
    (hb : red b ≠ 0) (hc : red c ≠ 0) (hs : s=1 ∨ s= -1) :
    let T := finitePoleAbscissa j (x:ℚ_[p])
    let Y : ℚ_[p] := 6545*((b:ℚ_[p])*(c:ℚ_[p]))^2
    IsSquare (signedEdgeTest T ((x:ℚ_[p])^2*Y) (s:ℚ_[p]) i) ↔
      IsSquare (finitePhysicalClass (K := ZMod p) j) := by
  let T := finitePoleAbscissa j x
  let Y : ℤ_[p] := 6545*(b*c)^2
  have Y0 : Y ≠ 0 := by
    intro e
    have eu : red Y=6545*(red b*red c)^2 := by simp [Y,map_ofNat]
    have hn : (6545:ZMod p) ≠ 0 := finite_full_unit (k := 1) hgood (by decide)
    rw [e,map_zero] at eu
    exact (mul_ne_zero hn (pow_ne_zero 2 (mul_ne_zero hb hc))) eu.symm
  have x0 := PadicInt.coe_ne_zero.mpr hx0
  have y0 := PadicInt.coe_ne_zero.mpr Y0
  have w0 : finiteWeight (K := ℚ_[p]) i ≠ 0 := by
    fin_cases i <;> norm_num [finiteWeight]
  have m0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero w0 x0) y0)
  have E := (finite_int_square_iff (x := finiteScaledTest x Y T s i)).symm.trans
    (finite_scaled_test_iff j i hgood h8 hx hb hc hs)
  have coe : ((finiteScaledTest x Y T s i : ℤ_[p]):ℚ_[p]) =
      finiteScaledTest (x:ℚ_[p]) (Y:ℚ_[p]) (T:ℚ_[p]) (s:ℚ_[p]) i := by
    exact map_finite_scaled PadicInt.Coe.ringHom x Y T s i
  have coeT : (T:ℚ_[p])=finitePoleAbscissa j (x:ℚ_[p]) := by
    exact map_finite_abscissa PadicInt.Coe.ringHom x j
  have coeY : (Y:ℚ_[p])=6545*((b:ℚ_[p])*(c:ℚ_[p]))^2 := by
    exact map_finite_ordinate PadicInt.Coe.ringHom b c
  rw [coe,finite_signed_scaling x0 y0] at E
  have W := (finite_mul_square_iff m0 (IsSquare.sq _)).symm.trans E
  simpa only [coeT,coeY] using W

end Padic

#print axioms signed_edge_finite_pole_iff
end MagicSquares.Witness.EdgeSieve
