import MagicSquareResearch.ThreePrimeLayoutContent

/-! Gaussian gcd bounds for the opposite pairs of a primitive magic square at arbitrary center. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter MagicSquares.Witness

/-- A common divisor can be tested after conjugating each root separately. -/
def orientedRoot (w : G) (flip : Bool) : G := if flip then star w else w

def tripleGCD (w : Fin 4 → G) (o : Fin 4) (flip : Fin 3 → Bool) : G :=
  let v := fun i => orientedRoot (w (retained o i)) (flip i)
  EuclideanDomain.gcd (v 0) (EuclideanDomain.gcd (v 1) (v 2))

private theorem triple_dvd (w : Fin 4 → G) (o : Fin 4) (flip : Fin 3 → Bool) (i : Fin 3) :
    tripleGCD w o flip ∣ orientedRoot (w (retained o i)) (flip i) := by
  dsimp only [tripleGCD]
  fin_cases i
  · exact EuclideanDomain.gcd_dvd_left _ _
  · exact (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
  · exact (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)

private theorem norm_oriented (w : G) (flip : Bool) : normZ (orientedRoot w flip)=normZ w := by
  cases flip <;> simp [orientedRoot,normZ_star]

private theorem cast_back {p : ℕ} {w : G} {flip : Bool} (h : (p:G) ∣ orientedRoot w flip) :
    (p:G) ∣ w := by
  cases flip
  · exact h
  · obtain ⟨v,hv⟩ := h
    exact ⟨star v,by simpa [orientedRoot,star_mul,mul_comm] using congrArg star hv⟩

private theorem gcd_primitive {e : ℕ} {a b : ℤ} {w : Fin 4 → G}
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (N : ∀ j, normZ (w j)=(e:ℤ)^2) (D : ∀ j, offset (w j)=directions a b j)
    (o : Fin 4) (flip : Fin 3 → Bool) : EFEComposite.Primitive (tripleGCD w o flip) := by
  let g := tripleGCD w o flip
  apply Nat.coprime_of_dvd'
  intro p hp hx hy
  exfalso
  obtain ⟨x,xx⟩ := Int.natCast_dvd.mpr hx
  obtain ⟨y,yy⟩ := Int.natCast_dvd.mpr hy
  have pg : (p:G) ∣ g := ⟨⟨x,y⟩,by ext <;> simp [g,xx,yy]⟩
  have pw (i : Fin 3) : (p:G) ∣ w (retained o i) := cast_back (pg.trans (triple_dvd w o flip i))
  have pe : p ∣ e := by
    obtain ⟨v,hv⟩ := pw 0
    have H := N (retained o 0)
    rw [hv,normZ_mul,show normZ (p:G)=(p:ℤ)^2 by simp [normZ]] at H
    apply hp.dvd_of_dvd_pow (n:=2)
    exact_mod_cast (show (p:ℤ) ∣ (e:ℤ)^2 by
      rw [←H]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _)
  have pd (i : Fin 3) : (p:ℤ) ∣ directions a b (retained o i) := by
    rw [←D]
    exact (dvd_pow_self _ (by decide : 2≠0)).trans (FullPrime.rational_square_divides_offset (pw i))
  have po := primitive_center_prime_mod_four hp pe prim sq
  have sep : retained o 0 ≠ retained o 1 := by fin_cases o <;> decide
  exact no_two_directions hp (by omega) sep (primitive_center_prime_not_dvd_both_offsets prim hp pe)
    ⟨pd 0,pd 1⟩

/-- Bound for every representation of the four physical displacements. -/
theorem triple_gcd_of_roots {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    {w : Fin 4 → G} (N : ∀ j, normZ (w j)=(e:ℤ)^2) (D : ∀ j, offset (w j)=directions a b j) :
    ∀ o flip, EFEComposite.Primitive (tripleGCD w o flip) ∧
        normZ (tripleGCD w o flip)^2 < (if o.val<2 then 2 else 3)*(e:ℤ)^2 := by
  intro o flip
  let g := tripleGCD w o flip
  have gp := gcd_primitive prim sq N D o flip
  refine ⟨gp,?_⟩
  have odd : Odd ((e:ℤ)^2) := (show Odd (e:ℤ) by exact_mod_cast primitive_center_odd prim sq).pow
  obtain ⟨z,hz⟩ := triple_dvd w o flip 0
  have nz := (norm_oriented (w (retained o 0)) (flip 0)).trans (N _)
  rw [hz,normZ_mul] at nz
  have og : Odd (normZ g) := (Int.odd_mul.mp (nz ▸ odd)).1
  have lay : Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)) := by
    simp only [D]
    exact ⟨a,b,Or.inl rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  have nonzero (j : Fin 4) : offset (w j)≠0 := by
    rw [D]
    let c : Fin 4 → Fin 3 × Fin 3 := ![(0,0),(0,2),(2,1),(1,2)]
    have eq : grid ((e:ℤ)^2) a b (c j).1 (c j).2=(e:ℤ)^2+directions a b j := by
      fin_cases j <;> simp [c,grid,directions] <;> ring
    intro zero
    rw [zero,add_zero] at eq
    have col := inj (eq.trans (show (e:ℤ)^2=grid ((e:ℤ)^2) a b 1 1 by simp [grid]))
    have off : ∀ k, c k ≠ (1,1) := by decide
    exact off j (Prod.ext col.1 col.2)
  apply layout_common_factor gp og (by positivity) odd N nonzero lay o
  intro i
  have dv := triple_dvd w o flip i
  by_cases f : flip i=true
  · exact Or.inr (by simpa [orientedRoot,f] using dv)
  · exact Or.inl (by simpa [orientedRoot,f] using dv)

/-- The four opposite pairs admit simultaneous signed Gaussian roots.
Every independently oriented triple has primitive gcd and obeys the
strict bound, without a restriction on the factorization of the center. -/
theorem primitive_grid_triple_gcd {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ∃ w : Fin 4 → G, (∀ j, normZ (w j)=(e:ℤ)^2 ∧ offset (w j)=directions a b j) ∧
      ∀ o flip, EFEComposite.Primitive (tripleGCD w o flip) ∧
        normZ (tripleGCD w o flip)^2 < (if o.val<2 then 2 else 3)*(e:ℤ)^2 := by
  have roots (j : Fin 4) : ∃ v : G, normZ v=(e:ℤ)^2 ∧ offset v=directions a b j := by
    obtain ⟨⟨_,u,U⟩,⟨_,v,V⟩⟩ := PrimeSlopes.integer_grid_pair sq j
    obtain ⟨w,hn,hd⟩ := GlobalQuartet.square_pair_integer U.symm V.symm
    exact ⟨w,by simpa [normZ_eq,GaussianInt.abs_natCast_norm] using congrArg (fun n : ℕ => (n:ℤ)) hn,
      by simpa [offset,pow_two] using hd⟩
  choose w N D using roots
  exact ⟨w,fun j => ⟨N j,D j⟩,triple_gcd_of_roots he prim inj sq N D⟩

#print axioms triple_gcd_of_roots
#print axioms primitive_grid_triple_gcd
end ThreePrimeResidual.Physical
