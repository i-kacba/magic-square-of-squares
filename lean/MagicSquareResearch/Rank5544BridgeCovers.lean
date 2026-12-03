import MagicSquareResearch.Rank5544Bridge

/-! Reduction of RankInput to the three nonidentity isogeny covers. -/
namespace MagicSquareRank5544

open MagicSquareCorner5544 MagicSquareCommonAbscissa

/-- Rational affine chart of the quartic for the x-squareclass d, with the
torsion and infinite points removed. -/
def HasCover (d : ℕ) : Prop :=
  ∃ q n : ℚ, q ≠ 0 ∧ n ≠ 0 ∧ n^2 = (d:ℚ)*q^4+(a:ℚ)*q^2+(b:ℚ)/d

theorem cover_iff (d : ℕ) (hd : d ≠ 0) : HasCover d ↔
    ∃ x y q : ℚ, OnCurve x y ∧ y ≠ 0 ∧ x = (d:ℚ)*q^2 := by
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  constructor
  · rintro ⟨q,n,hq,hn,eq⟩
    refine ⟨d*q^2,d*q*n,q,?_,mul_ne_zero (mul_ne_zero hdq hq) hn,rfl⟩
    unfold OnCurve
    rw [mul_pow, eq]
    norm_num [e,f,a,b]
    field_simp
    ring
  · rintro ⟨x,y,q,h,hy,hx⟩
    have hq : q ≠ 0 := by
      intro ez
      simp only [ez,zero_pow (by decide : 2 ≠ 0),mul_zero] at hx
      exact hy (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp (by simpa [OnCurve,hx] using h))
    refine ⟨q,y/(d*q),hq,div_ne_zero hy (mul_ne_zero hdq hq),?_⟩
    rw [div_pow,h,hx]
    norm_num [e,f,a,b]
    field_simp
    ring

private def movedX (x : ℚ) : Fin 4 → ℚ :=
  ![x,e*f/x,e*(x-f)/(x-e),f*(x-e)/(x-f)]
private def movedY (x y : ℚ) : Fin 4 → ℚ :=
  ![y,e*f*y/x^2,e*(e-f)*y/(x-e)^2,f*(f-e)*y/(x-f)^2]
private def coefficient : Fin 4 → ℕ :=
  ![1,2175183219209*58081025406250,2175183219209,58081025406250]
private def multiplier (x y : ℚ) : Fin 4 → ℚ :=
  ![1,1/x,(x-f)/y,(x-e)/y]

private theorem translations {x y : ℚ} (h : OnCurve x y) (hy : y ≠ 0) (i : Fin 4) :
    OnCurve (movedX x i) (movedY x y i) ∧ movedY x y i ≠ 0 ∧ dup (movedX x i) = dup x ∧
    movedX x i = (coefficient i:ℚ)*x*(multiplier x y i)^2 := by
  have hn : x*(x-e)*(x-f) ≠ 0 := h ▸ pow_ne_zero _ hy
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  have he := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have hf := (mul_ne_zero_iff.mp hn).2
  have en : e ≠ 0 := by norm_num [e]
  have fnn : f ≠ 0 := by norm_num [f]
  have ef : e-f ≠ 0 := by norm_num [e,f]
  have fe : f-e ≠ 0 := by norm_num [e,f]
  have hh : y^2 = x*(x-e)*(x-f) := h
  have ym : movedY x y i ≠ 0 := by
    fin_cases i <;> simp [movedY, hy,hx,he,hf,en,fnn,ef,fe]
  have hm : OnCurve (movedX x i) (movedY x y i) := by
    fin_cases i <;> simp [OnCurve,movedX,movedY,div_pow,mul_pow,hh] <;> field_simp <;> ring
  refine ⟨hm,ym,?_,?_⟩
  · have mn : movedX x i * (movedX x i-e) * (movedX x i-f) ≠ 0 := hm ▸ pow_ne_zero _ ym
    unfold dup
    apply (div_eq_div_iff (by rw [show 4*movedX x i*(movedX x i-e)*(movedX x i-f) =
        4*(movedX x i*(movedX x i-e)*(movedX x i-f)) by ring]; exact mul_ne_zero (by norm_num) mn)
      (by rw [show 4*x*(x-e)*(x-f) = 4*(x*(x-e)*(x-f)) by ring]; exact mul_ne_zero (by norm_num) hn)).mpr
    fin_cases i <;> simp [movedX] <;> field_simp <;> ring
  · fin_cases i <;> simp [movedX,multiplier,coefficient,div_pow,hh,e,f] <;>
      (field_simp [e,f]; try ring)

private def representatives : List ℕ := [1,85,9997,849745]

private theorem normalize_table : ∀ d ∈ survivors, ∃ c ∈ representatives,
    ∃ i : Fin 4, (coefficient i*d*c).sqrt^2 = coefficient i*d*c := by decide +kernel

/-- Rational two-torsion moves any point into one of four explicit classes,
preserving its doubled abscissa. -/
theorem normalized_point {x y : ℚ} (h : OnCurve x y) (hy : y ≠ 0) :
    ∃ c ∈ representatives, ∃ u v q : ℚ, OnCurve u v ∧ v ≠ 0 ∧ dup u = dup x ∧ u = (c:ℚ)*q^2 := by
  have hn : x*(x-e)*(x-f) ≠ 0 := h ▸ pow_ne_zero _ hy
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  obtain ⟨d,hd,t,ht⟩ := rational_shifted_class hx (by rw [shifted_factorization]; exact h)
  obtain ⟨c,hc,i,hi⟩ := normalize_table d hd
  obtain ⟨hm,ym,dupEq,eq⟩ := translations h hy i
  have hc0 : (c:ℚ) ≠ 0 := by
    have hcn : c ≠ 0 := by rintro rfl; simp [representatives] at hc
    exact_mod_cast hcn
  have eo : ((coefficient i*d*c).sqrt:ℚ)^2 = (coefficient i:ℚ)*d*c := by exact_mod_cast hi
  refine ⟨c,hc,_,_,(coefficient i*d*c).sqrt*t*multiplier x y i/c,hm,ym,dupEq,?_⟩
  rw [eq,ht,div_pow,mul_pow,mul_pow,eo]
  field_simp

/-- The nonidentity elements in the quotient by rational two-torsion. -/
def NoCovers : Prop := ¬HasCover 85 ∧ ¬HasCover 9997 ∧ ¬HasCover 849745

private theorem split_translation (obs : NoCovers) {x y : ℚ} (h : OnCurve x y) (hy : y ≠ 0) :
    ∃ u : ℚ, Split u ∧ dup u = dup x := by
  obtain ⟨c,hc,u,v,q,hu,hv,hd,eq⟩ := normalized_point h hy
  simp [representatives] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨u,split_of_square hu hv ((isSquare_iff_exists_sq _).mpr ⟨q,by simpa using eq⟩),hd⟩
  · exact (obs.1 ((cover_iff _ (by decide)).mpr ⟨u,v,q,hu,hv,eq⟩)).elim
  · exact (obs.2.1 ((cover_iff _ (by decide)).mpr ⟨u,v,q,hu,hv,eq⟩)).elim
  · exact (obs.2.2 ((cover_iff _ (by decide)).mpr ⟨u,v,q,hu,hv,eq⟩)).elim

theorem rankInput_iff_noCovers : RankInput ↔ NoCovers := by
  constructor
  · intro rank
    have noCover (d : ℕ) (hd : d ≠ 0) : ¬ HasCover d := by
      intro ex
      obtain ⟨x,y,q,h,hy,_⟩ := (cover_iff d hd).mp ex
      apply hy (rank (x-20085402875153) y ?_)
      unfold OnCurve at h
      norm_num [e,f] at h
      linear_combination h
    exact ⟨noCover _ (by decide),noCover _ (by decide),noCover _ (by decide)⟩
  · intro obs x y h
    by_contra hy
    have eq := shifted_model h
    dsimp only at eq
    rw [shifted_factorization] at eq
    obtain ⟨x₀,h₀,_⟩ := split_translation obs eq hy
    let P (n : ℕ) := ∃ x : ℚ, Split x ∧ (-padicValRat 2 x).toNat = n
    have ex : ∃ n, P n := ⟨_,x₀,h₀,rfl⟩
    classical
    obtain ⟨z,hz,ez⟩ := Nat.find_spec ex
    obtain ⟨u,v,hu,hv,ed⟩ := half_of_split hz
    obtain ⟨w,hw,ew⟩ := split_translation obs hu hv
    have lt := dup_valuation hw
    rw [ew,ed,ez] at lt
    exact (Nat.not_lt_of_ge (Nat.find_min' ex ⟨w,hw,rfl⟩)) lt

#print axioms normalized_point
#print axioms rankInput_iff_noCovers

end MagicSquareRank5544

