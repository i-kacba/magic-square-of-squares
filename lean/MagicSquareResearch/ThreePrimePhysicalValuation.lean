import MagicSquareResearch.ThreePrimePhysicalWords

/-! The intermediate marker is detectable from the actual displacement alone. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter

def Middle (p : ℕ) (d : ℤ) := (p:ℤ)^2 ∣ d ∧ ¬(p:ℤ)^3 ∣ d

private theorem scaleOffset (s : ℤ) (w : G) : offset ((s:G)*w)=s^2*offset w := by
  simp only [offset,mul_pow,←Int.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,add_zero]

private theorem extremeUnit {p : ℕ} (hp : p.Prime) {a z : G} (C : Component p a)
    (u : IsUnit (C.f z)) {n : ℕ} (hn : 2≤n) :
    ¬(p:ℤ) ∣ offset ((star a)^n*z) := by
  let w := (star a)^n*z
  let _ : Fact (1 < p^2) := ⟨one_lt_pow₀ hp.one_lt (by decide)⟩
  have U : IsUnit (C.f w) := by simpa [w] using (C.other.pow n).mul u
  have zero : C.f (star w)=0 := by
    have H : C.f a^n=0 := by
      rw [show n=2+(n-2) by omega,pow_add,C.kill,zero_mul]
    simp [w,star_mul,star_pow,H]
  have D : IsUnit (diff C.f w) := by simpa [diff,zero] using U.pow 2
  rw [diff_eq] at D
  have scalar := isUnit_of_mul_isUnit_right D
  rintro ⟨h,hh⟩
  change offset w=(p:ℤ)*h at hh
  rw [hh,Int.cast_mul,Int.cast_natCast] at scalar
  have up : IsUnit (p:ZMod (p^2)) := isUnit_of_mul_isUnit_left scalar
  exact ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (d:=2) (by decide) (a:=p)).mp up) (dvd_refl _)

/-- For every column, the unique genuine intermediate p-exponent is equivalent
to exact p-adic divisibility of the integer displacement by p². -/
theorem marker_iff_middle {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (odd : p%2=1)
    {a b c : G} (ha : normZ a=p) (hb : normZ b=q) (hc : normZ c=r)
    {M : Rows} {x y : ℤ} (hm : Matches M a b c x y) (j : Fin 4) :
    M.P j=1 ↔ Middle p (directions x y j) := by
  obtain ⟨C⟩ := component hp odd ha
  obtain ⟨ub,vb⟩ := norm_units hp hq pq hb C.f
  obtain ⟨uc,vc⟩ := norm_units hp hr pr hc C.f
  let z := block b 2 (M.Q j)*block c 2 (M.R j)
  have bz : IsUnit (C.f z) := by
    simpa [z,block] using ((ub.pow (M.Q j).val).mul (vb.pow (2-(M.Q j).val))).mul
      ((uc.pow (M.R j).val).mul (vc.pow (2-(M.R j).val)))
  have N : a*star a=(p:G) := by rw [←Zsqrtd.norm_eq_mul_conj,←normZ_eq,ha,Int.cast_natCast]
  have eq : Middle p (directions x y j) ↔ Middle p (offset (M.col a b c j)) := by
    rcases abs_eq_abs.mp (hm j) with H|H <;> simp [H,Middle]
  rw [eq]
  have W : M.col a b c j=block a 4 (M.P j)*z := by dsimp [Rows.col,word,z]; ring
  rw [W]
  generalize M.P j=i
  fin_cases i
  · have H := extremeUnit hp C bz (n:=4) (by decide)
    simp only [block,pow_zero,one_mul,Nat.sub_zero]
    constructor
    · intro bad; exact (by decide : (0:Fin 3)≠1) bad |>.elim
    · intro K; exact (H ((dvd_pow_self _ (by decide : 2≠0)).trans K.1)).elim
  · have E : block a 4 1*z = (p:G)*((star a)^2*z) := by rw [←N]; unfold block; norm_num; ring
    have U := extremeUnit hp C bz (n:=2) (by decide)
    have nz : (p:ℤ)^2 ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    change (1:Fin 3)=1 ↔ Middle p (offset (block a 4 1*z))
    rw [E,←Int.cast_natCast,scaleOffset]
    refine ⟨fun _ => ⟨dvd_mul_right ..,?_⟩,fun _ => rfl⟩
    rintro ⟨t,ht⟩
    apply U
    refine ⟨t,mul_left_cancel₀ nz ?_⟩
    linear_combination ht
  · have E : block a 4 2*z = (((p:ℤ)^2:ℤ):G)*z := by
      rw [Int.cast_pow,Int.cast_natCast,←N]
      change a^2*(star a)^2*z=(a*star a)^2*z
      rw [mul_pow]
    change (2:Fin 3)=1 ↔ Middle p (offset (block a 4 2*z))
    rw [E,scaleOffset]
    constructor
    · intro bad; exact (by decide : (2:Fin 3)≠1) bad |>.elim
    · intro K
      exact (K.2 ⟨(p:ℤ)*offset z,by ring⟩).elim

#print axioms marker_iff_middle
end ThreePrimeResidual.Physical
