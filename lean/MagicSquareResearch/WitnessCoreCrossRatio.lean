import MagicSquareResearch.CubeCoreBoard
import MagicSquareResearch.ResidueBranches

/-! A fixed cross-ratio obstruction and a restriction on its reduced denominator. -/
namespace MagicSquareCenter.Witness.CoreCrossRatio

open MagicSquareCenter.CubeCore

def Cross (e : ℕ) (a b : ℤ) (u v : ℕ) : Prop :=
  (u:ℤ)^2*((e:ℤ)^2-a)*((e:ℤ)^2-b) = (v:ℤ)^2*(e:ℤ)^2*((e:ℤ)^2-a-b)

theorem cross_of_roots {e u v : ℕ} {a b : ℤ}
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (h : u * root (grid ((e:ℤ)^2) a b) 0 1 * root (grid ((e:ℤ)^2) a b) 1 0 =
      v * root (grid ((e:ℤ)^2) a b) 0 0 * e) : Cross e a b u v := by
  let G := grid ((e:ℤ)^2) a b
  have H : ((u:ℤ) * (root G 0 1:ℤ) * (root G 1 0:ℤ))^2 =
      ((v:ℤ) * (root G 0 0:ℤ) * (e:ℤ))^2 := by
    exact_mod_cast congrArg (fun x : ℕ => x^2) h
  dsimp only [G] at H
  simp only [mul_pow,root_sq sq,value_grid] at H
  simpa [Cross,axis,sub_eq_add_neg,add_assoc,mul_assoc,mul_comm,mul_left_comm] using H

private theorem ratio_integer_square {u v e j k l : ℤ} (hk : k≠0)
    (h : u^2*j^2*k^2=(v*e)^2*(2*k^2-l^2)) :
    ∃ z : ℤ, z^2=2*(v*e)^2-(u*j)^2 := by
  have H : (u:ℚ)^2*(j:ℚ)^2*(k:ℚ)^2=((v:ℚ)*e)^2*(2*(k:ℚ)^2-(l:ℚ)^2) := by
    exact_mod_cast h
  have K : (k:ℚ)≠0 := by exact_mod_cast hk
  have E : (((2*(v*e)^2-(u*j)^2):ℤ):ℚ)=((v:ℚ)*e*l/k)^2 := by
    push_cast
    field_simp
    linear_combination -H
  have I : IsSquare (2*(v*e)^2-(u*j)^2) :=
    Rat.isSquare_intCast_iff.mp ((isSquare_iff_exists_sq _).mpr ⟨_,E⟩)
  obtain ⟨z,hz⟩ := I.exists_sq
  exact ⟨z,hz.symm⟩

private theorem sum_sq_zero {p : ℕ} [Fact p.Prime] (h3 : p%4=3)
    {x y : ZMod p} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  by_cases hy : y=0
  · have hx : x^2=0 := by simpa [hy] using h
    exact ⟨by by_contra hn; exact pow_ne_zero 2 hn hx,hy⟩
  have S : IsSquare (-1:ZMod p) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨x/y,?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero 2 hy)]
    linear_combination -h
  exact False.elim ((ZMod.exists_sq_eq_neg_one_iff.mp S) h3)

private theorem vanishing_leg {p u v e : ℕ} [Fact p.Prime] (h3 : p%4=3)
    (hu : (u:ZMod p)≠0) (hv : (v:ZMod p)=0) {j z : ℤ}
    (h : z^2=2*((v:ℤ)*e)^2-((u:ℤ)*j)^2) : (j:ZMod p)=0 := by
  have H := congrArg (Int.castRingHom (ZMod p)) h
  have E : (z:ZMod p)^2+((u:ZMod p)*(j:ZMod p))^2=0 := by
    simp [hv] at H
    linear_combination H
  exact (mul_eq_zero.mp (sum_sq_zero h3 E).2).resolve_left hu

/-- An odd nonsplit prime is absent from the reduced denominator. -/
theorem denominator_no_nonsplit {p e u v : ℕ} {a b : ℤ}
    (hp : p.Prime) (h3 : p%4=3) (co : u.Coprime v) (hv : p∣v)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (h : Cross e a b u v) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m : ℤ := (e:ℤ)^2
  have S (i j : Fin 3) : 0 < m+axis i*a+axis j*b ∧
      ∃ r : ℤ, r^2=m+axis i*a+axis j*b := by
    have H := sq (position i j).1 (position i j).2
    change PositiveSquare (value (grid m a b) i j) at H
    rw [value_grid] at H
    obtain ⟨pos,r,hr⟩ := H
    exact ⟨pos,r,hr.symm⟩
  obtain ⟨jp,j,hj⟩ : 0 < m-a ∧ ∃ j:ℤ,j^2=m-a := by
    simpa [axis,sub_eq_add_neg] using S 0 1
  obtain ⟨kp,k,hk⟩ : 0 < m-b ∧ ∃ k:ℤ,k^2=m-b := by
    simpa [axis,sub_eq_add_neg] using S 1 0
  obtain ⟨_,l,hl⟩ : 0 < m+a-b ∧ ∃ l:ℤ,l^2=m+a-b := by
    simpa [axis,sub_eq_add_neg] using S 2 0
  obtain ⟨_,n,hn⟩ : 0 < m-a+b ∧ ∃ n:ℤ,n^2=m-a+b := by
    simpa [axis,sub_eq_add_neg] using S 0 2
  obtain ⟨_,r,hr⟩ : 0 < m-a-b ∧ ∃ r:ℤ,r^2=m-a-b := by
    simpa [axis,sub_eq_add_neg] using S 0 0
  have jz : j≠0 := by intro z; rw [z,zero_pow (by decide)] at hj; omega
  have kz : k≠0 := by intro z; rw [z,zero_pow (by decide)] at hk; omega
  have H : (u:ℤ)^2*(m-a)*(m-b)=(v:ℤ)^2*m*(m-a-b) := h
  have E₁ : (u:ℤ)^2*j^2*k^2=((v:ℤ)*e)^2*(2*k^2-l^2) := by
    rw [hj,hk,hl,H]
    dsimp [m]
    ring
  have E₂ : (u:ℤ)^2*k^2*j^2=((v:ℤ)*e)^2*(2*j^2-n^2) := by
    calc
      _ = (u:ℤ)^2*(m-a)*(m-b) := by rw [hj,hk]; ring
      _ = _ := H
      _ = _ := by rw [hj,hn]; dsimp [m]; ring
  obtain ⟨z,hz⟩ := ratio_integer_square kz E₁
  obtain ⟨w,hw⟩ := ratio_integer_square jz E₂
  have v0 : (v:ZMod p)=0 := (ZMod.natCast_eq_zero_iff v p).mpr hv
  have u0 : (u:ZMod p)≠0 := by
    intro z
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff u p).mp z) hv
    exact hp.not_dvd_one (co.gcd_eq_one ▸ d)
  have J := vanishing_leg (e:=e) h3 u0 v0 hz
  have K := vanishing_leg (e:=e) h3 u0 v0 hw
  have A : r^2+(e:ℤ)^2=j^2+k^2 := by
    rw [hr,hj,hk]
    dsimp [m]
    ring
  have Am := congrArg (Int.castRingHom (ZMod p)) A
  have Z : (r:ZMod p)^2+(e:ZMod p)^2=0 := by simpa [J,K] using Am
  have ed : p∣e := (ZMod.natCast_eq_zero_iff e p).mp (sum_sq_zero h3 Z).2
  have impossible := primitive_center_prime_mod_four hp ed prim sq
  omega

/-- The gap of the squared reduced ratio is supported on the two axis steps. -/
theorem ratio_gap_dvd_steps {e u v : ℕ} {a b : ℤ}
    (co : u.Coprime v) (h : Cross e a b u v) : (u:ℤ)^2-(v:ℤ)^2 ∣ a*b := by
  let m : ℤ := (e:ℤ)^2
  have H : (u:ℤ)^2*(m-a)*(m-b)=(v:ℤ)^2*m*(m-a-b) := h
  have S : IsCoprime ((u:ℤ)^2) ((v:ℤ)^2) :=
    ((Nat.isCoprime_iff_coprime.mpr co).pow_left).pow_right
  have D : IsCoprime ((u:ℤ)^2-(v:ℤ)^2) ((v:ℤ)^2) := by
    obtain ⟨x,y,h⟩ := S
    exact ⟨x,x+y,by linear_combination h⟩
  apply D.dvd_of_dvd_mul_left
  refine ⟨-((m-a)*(m-b)),?_⟩
  linear_combination H

/-- A prime congruent to three modulo eight is absent from the reduced numerator. -/
theorem numerator_no_three_mod_eight {p e u v : ℕ} {a b : ℤ}
    (hp : p.Prime) (h8 : p%8=3) (co : u.Coprime v) (hu : p∣u)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (h : Cross e a b u v) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have u0 : (u:ZMod p)=0 := (ZMod.natCast_eq_zero_iff u p).mpr hu
  have v0 : (v:ZMod p)≠0 := by
    intro z
    have d := Nat.dvd_gcd hu ((ZMod.natCast_eq_zero_iff v p).mp z)
    exact hp.not_dvd_one (co.gcd_eq_one ▸ d)
  have e0 : (e:ZMod p)≠0 := by
    intro z
    have h4 := primitive_center_prime_mod_four hp ((ZMod.natCast_eq_zero_iff e p).mp z) prim sq
    omega
  unfold Cross at h
  have E : (u:ZMod p)^2*((e:ZMod p)^2-(a:ZMod p))*((e:ZMod p)^2-(b:ZMod p)) =
      (v:ZMod p)^2*(e:ZMod p)^2*((e:ZMod p)^2-(a:ZMod p)-(b:ZMod p)) := by
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ZMod p)) h
  have M : (e:ZMod p)^2-(a:ZMod p)-(b:ZMod p)=0 := by
    simp only [u0,zero_pow (by decide : 2≠0),zero_mul] at E
    exact (mul_eq_zero.mp E.symm).resolve_left
      (mul_ne_zero (pow_ne_zero 2 v0) (pow_ne_zero 2 e0))
  let r := root (grid ((e:ℤ)^2) a b) 2 2
  have H : (r:ℤ)^2=(e:ℤ)^2+a+b := by
    dsimp [r]
    rw [root_sq sq,value_grid]
    simp [axis]
  have F : (r:ZMod p)^2=(e:ZMod p)^2+(a:ZMod p)+(b:ZMod p) := by
    simpa only [Int.cast_add,Int.cast_pow,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ZMod p)) H
  have H' : (r:ZMod p)^2=2*(e:ZMod p)^2 := by
    linear_combination F-M
  have is2 : IsSquare (2:ZMod p) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨(r:ZMod p)/(e:ZMod p),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero 2 e0),H']
  have p2 : p≠2 := by omega
  have := (ZMod.exists_sq_eq_two_iff p2).mp is2
  omega

theorem no_fixed_fibre {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ¬ Cross e a b 10295 8119 := by
  intro h
  exact denominator_no_nonsplit (p:=23) (by decide) (by decide) (by decide) (by decide) prim sq h

def controlGrid := grid 525625 401016 (-122400)

def controlRoots₀ : Fin 3→ℕ := ![497,353,47]
def controlRoots₁ : Fin 3→ℕ := ![805,725,635]

theorem control_six :
    (∀ j, (controlRoots₀ j:ℤ)^2=value controlGrid 0 j ∧
      (controlRoots₁ j:ℤ)^2=value controlGrid 1 j) ∧
    (∀ j, let n := (value controlGrid 2 j).toNat
          0<n ∧ n.sqrt^2≠n) ∧ Lines controlGrid 1576875 := by
  refine ⟨?_,?_,grid_lines _ _ _⟩ <;> decide +kernel

theorem control_ratio :
    Cross 725 401016 (-122400) 10295 8119 ∧ Nat.Coprime 10295 8119 ∧
    (497:ℕ)*725*8119=353*805*10295 := by
  unfold Cross
  decide +kernel

#print axioms cross_of_roots
#print axioms denominator_no_nonsplit
#print axioms ratio_gap_dvd_steps
#print axioms numerator_no_three_mod_eight
#print axioms no_fixed_fibre
#print axioms control_six
#print axioms control_ratio

end MagicSquareCenter.Witness.CoreCrossRatio
