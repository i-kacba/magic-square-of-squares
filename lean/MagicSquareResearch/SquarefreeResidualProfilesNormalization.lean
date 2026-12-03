import MagicSquareResearch.SquarefreeProfileCertificate

/-! Exact signed, permuted and scaled interpretations of the existing profile. -/
namespace SquarefreeResidualProfiles

open SquarefreeProfileCertificate GlobalQuartet

def entries (p : Profile) : Fin 4 → ℕ := ![p.1,p.2.1,p.2.2.1,p.2.2.2]

def signed (p : Profile) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (j : Fin 4) : ℤ :=
  signInt (s j)*(entries p (σ j):ℤ)

theorem signed_abs (p : Profile) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (j : Fin 4) :
    (signed p σ s j).natAbs = entries p (σ j) := by
  cases h : s j <;> simp [signed,signInt,h]

private theorem magnitude_sign (z : ℤ) : (z.natAbs:ℤ)*signInt (decide (0≤z))=z := by
  rw [Int.natCast_natAbs]
  by_cases h : 0≤z
  · simp [signInt,h,abs_of_nonneg h]
  · simp [signInt,h,abs_of_neg (lt_of_not_ge h)]

theorem cast_ne_zero {c : Fin 4 → ℤ} (ne : c≠0) : (fun j => (c j:ℚ))≠0 := by
  intro eq
  apply ne
  funext j
  have E := congrFun eq j
  change (c j:ℚ)=0 at E
  exact_mod_cast E

/-- The canonical sorting permutation and the positive gcd recover the
original normal with its original signs. -/
theorem decompose (c : Fin 4 → ℤ) (ne : c≠0) :
    ∃ (g : ℕ) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool),
      0<g ∧ ∀ j, c j = (g:ℤ)*signed (profile c) σ s j := by
  let w (j : Fin 4) := (c j).natAbs
  let p := Tuple.sort w
  let a (j : Fin 4) := w (p j)
  let g := Nat.gcd (Nat.gcd (a 0) (a 1)) (Nat.gcd (a 2) (a 3))
  have gd (j : Fin 4) : g ∣ a j := by
    dsimp only [g]
    fin_cases j
    · exact (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
    · exact (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
  have gp : 0<g := by
    by_contra! h
    have z : g=0 := by omega
    apply ne
    funext j
    have H := gd (p.symm j)
    rw [z,zero_dvd_iff,show a (p.symm j)=w j by simp [a]] at H
    exact Int.natAbs_eq_zero.mp H
  have E (i : Fin 4) : entries (profile c) i = a i/g := by fin_cases i <;> rfl
  have W (j : Fin 4) : w j = g*entries (profile c) (p.symm j) := by
    rw [E,mul_comm,Nat.div_mul_cancel (gd _)]
    simp [a]
  refine ⟨g,p.symm,fun j => decide (0≤c j),gp,fun j => ?_⟩
  have H := magnitude_sign (c j)
  change (w j:ℤ)*signInt (decide (0≤c j))=c j at H
  rw [W, Nat.cast_mul] at H
  dsimp only [signed]
  linear_combination -H

private theorem normalize_scale (g a b c d : ℕ) (gp : 0<g) :
    normalize (g*a) (g*b) (g*c) (g*d)=normalize a b c d := by
  unfold SquarefreeProfileCertificate.normalize
  simp only [Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ gp]

private theorem sorted_values {w u : Fin 4 → ℕ} (p : Equiv.Perm (Fin 4)) (g : ℕ)
    (mono : Monotone u) (eq : ∀ j, w (p j)=g*u j) :
    ∀ j, w (Tuple.sort w j)=g*u j := by
  have E : Monotone (w ∘ p) := by
    intro i j ij
    simp only [Function.comp_apply,eq]
    exact Nat.mul_le_mul_left _ (mono ij)
  have s := Tuple.comp_sort_eq_comp_iff_monotone.mpr E
  intro j
  exact (congrFun s j).symm.trans (eq j)

/-- For a sorted, normalized tuple, having that profile is equivalent to
being a positive integer scale of a signed permutation of the tuple. -/
theorem profile_eq_iff {c : Fin 4 → ℤ} (ne : c≠0) {p : Profile}
    (ordered : Monotone (entries p))
    (reduced : normalize (entries p 0) (entries p 1) (entries p 2) (entries p 3)=p) :
    profile c=p ↔ ∃ (g : ℕ) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool),
      0<g ∧ ∀ j, c j=(g:ℤ)*signed p σ s j := by
  constructor
  · intro E
    simpa only [E] using decompose c ne
  · rintro ⟨g,σ,s,gp,E⟩
    let w (j : Fin 4) := (c j).natAbs
    have H (j : Fin 4) : w (σ.symm j)=g*entries p j := by
      change (c (σ.symm j)).natAbs=_
      rw [E,Int.natAbs_mul,Int.natAbs_natCast,signed_abs,σ.apply_symm_apply]
    have V := sorted_values σ.symm g ordered H
    change normalize (w (Tuple.sort w 0)) (w (Tuple.sort w 1))
      (w (Tuple.sort w 2)) (w (Tuple.sort w 3))=p
    rw [V 0,V 1,V 2,V 3,normalize_scale _ _ _ _ _ gp,reduced]

/-- Every nonzero integer scaling retains the same gcd-normalized profile. -/
theorem profile_scale (c : Fin 4 → ℤ) {k : ℤ} (kne : k≠0) :
    profile (fun j => k*c j)=profile c := by
  let w (j : Fin 4) := (c j).natAbs
  let v (j : Fin 4) := (k*c j).natAbs
  let p := Tuple.sort w
  have E (j : Fin 4) : v (p j)=k.natAbs*w (p j) := Int.natAbs_mul _ _
  have V (j : Fin 4) : v (Tuple.sort v j)=k.natAbs*w (p j) :=
    sorted_values p k.natAbs (Tuple.monotone_sort w) E j
  change normalize (v (Tuple.sort v 0)) (v (Tuple.sort v 1))
    (v (Tuple.sort v 2)) (v (Tuple.sort v 3))=normalize (w (p 0)) (w (p 1)) (w (p 2)) (w (p 3))
  rw [V 0,V 1,V 2,V 3,normalize_scale _ _ _ _ _ (Int.natAbs_pos.mpr kne)]

theorem profile_eq_of_rational_multiple {c d : Fin 4 → ℤ} {q : ℚ} (qn : q≠0)
    (E : ∀ j, (d j:ℚ)=q*(c j:ℚ)) : profile d=profile c := by
  have dp : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have nc := Rat.num_ne_zero.mpr qn
  have dn : (q.den:ℤ)≠0 := by exact_mod_cast q.den_ne_zero
  have R : (q.den:ℚ)*q=(q.num:ℚ) := calc
    _ = (q.den:ℚ)*((q.num:ℚ)/q.den) := congrArg (fun x : ℚ => (q.den:ℚ)*x) q.num_div_den.symm
    _ = _ := by field_simp
  have H : (fun j => (q.den:ℤ)*d j)=(fun j => q.num*c j) := by
    funext j
    exact_mod_cast (show (q.den:ℚ)*(d j:ℚ)=(q.num:ℚ)*(c j:ℚ) by rw [E j,←mul_assoc,R])
  rw [←profile_scale d dn,H,profile_scale c nc]

/-- A rational line has only one normalized profile among its nonzero
integer vectors. -/
theorem profile_eq_of_mem_line {S : Submodule ℚ (Fin 4 → ℚ)}
    (dim : Module.finrank ℚ S≤1) {c d : Fin 4 → ℤ} (cn : c≠0) (dn : d≠0)
    (C : (fun j => (c j:ℚ))∈S) (D : (fun j => (d j:ℚ))∈S) :
    profile d=profile c := by
  let v (j : Fin 4) := (c j:ℚ)
  have sub : Submodule.span ℚ {v}≤S := (Submodule.span_singleton_le_iff_mem v S).mpr C
  have E : Submodule.span ℚ {v}=S := Submodule.eq_of_le_of_finrank_le sub
    (by rwa [finrank_span_singleton (cast_ne_zero cn)])
  rw [←E] at D
  obtain ⟨q,H⟩ := Submodule.mem_span_singleton.mp D
  have qn : q≠0 := by
    rintro rfl
    rw [zero_smul] at H
    exact cast_ne_zero dn H.symm
  exact profile_eq_of_rational_multiple qn (fun j => (congrFun H j).symm)

#print axioms profile_eq_iff
#print axioms profile_eq_of_mem_line
end SquarefreeResidualProfiles
