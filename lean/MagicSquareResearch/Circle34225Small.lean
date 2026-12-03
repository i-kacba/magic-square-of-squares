import MagicSquareResearch.Circle34225DescentClasses

/-! Terminating dyadic descent on both secondary cubics. -/
namespace Circle34225.Descent

theorem inversion {d x : ℚ} (hn : d≠0) (h : Upper d x) :
    dup d (44217*d*(43433*d)/x) = dup d x := by
  obtain ⟨xp,ap,bp⟩ := h
  have h1 : 44217*d*(43433*d)/x-44217*d= -44217*d*(x-43433*d)/x := by field_simp; ring
  have h2 : 44217*d*(43433*d)/x-43433*d= -43433*d*(x-44217*d)/x := by field_simp; ring
  unfold dup
  rw [h1,h2]
  field_simp [xp.ne',ap.ne',bp.ne',hn]
  ring


private theorem translate {d u : ℚ} (hd : Allowed d) (hu : Upper d u)
    (cl : Classes d u 4369 (-17*d) (-257*d)) :
    ∃ z, Split d z ∧ dup d z=dup d u := by
  obtain ⟨p,q,r,P,Q,R⟩ := cl
  have neg : d<0 := by rcases hd with h|h <;> rw [h] <;> norm_num
  have pn : p≠0 := by intro h; exact hu.1.ne' (by simp [P,h])
  let z := 44217*d*(43433*d)/u
  have za : z-44217*d=(-44217*d)*(u-43433*d)/u := by dsimp [z]; field_simp [hu.1.ne']; ring
  have zb : z-43433*d=(-43433*d)*(u-44217*d)/u := by dsimp [z]; field_simp [hu.1.ne']; ring
  have zp : 0<z := by dsimp [z]; apply div_pos _ hu.1; nlinarith only [sq_pos_of_ne_zero neg.ne]
  refine ⟨z,⟨⟨zp,by linarith,by linarith⟩,?_,?_,?_⟩,inversion neg.ne hu⟩
  · refine (isSquare_iff_exists_sq _).mpr ⟨51*13*d/p,?_⟩
    dsimp [z]; rw [P]; field_simp [pn]; ring
  · refine (isSquare_iff_exists_sq _).mpr ⟨51*d*r/p,?_⟩
    rw [za,R,P]; field_simp [pn]; ring
  · refine (isSquare_iff_exists_sq _).mpr ⟨13*d*q/p,?_⟩
    rw [zb,Q,P]; field_simp [pn]; ring

theorem no_split {d : ℚ} (hd : Allowed d) (x : ℚ) : ¬Split d x := by
  apply no_split_of_predecessor hd _ x
  intro t ht
  obtain ⟨u,y,hu,_,hy,e⟩ := halve_split ht
  rcases classes hd hu hy with c|c
  · obtain ⟨p,q,r,P,Q,R⟩ := c
    simp only [one_mul] at P Q R
    exact ⟨u,⟨hu,(isSquare_iff_exists_sq _).mpr ⟨p,P⟩,(isSquare_iff_exists_sq _).mpr ⟨q,Q⟩,
      (isSquare_iff_exists_sq _).mpr ⟨r,R⟩⟩,congrArg (dup _) e⟩
  · obtain ⟨z,hz,ez⟩ := translate hd hu c
    exact ⟨z,hz,congrArg (dup _) (ez.trans e)⟩

theorem small_cubics (D x y : ℚ) (hd : D=1 ∨ D=185)
    (C : y^2=x*(x-784*D)*(x-44217*D)) (p : 44217*D<x) : False := by
  let d := -D
  let u := x-44217*D
  have h : Allowed d := by rcases hd with h|h <;> simp [Allowed,d,h]
  have dp : 0<D := by rcases hd with h|h <;> rw [h] <;> norm_num
  have up : 0<u := sub_pos.mpr p
  have dn : d<0 := neg_lt_zero.mpr dp
  have curve : Curve d u y := by unfold Curve; dsimp [d,u]; linear_combination C
  have yn : y≠0 := by
    have H : 0<y^2 := curve ▸ mul_pos (mul_pos up (by linarith)) (by linarith)
    intro z; simp [z] at H
  obtain ⟨S,A,B⟩ := dup_sq curve yn
  have nz : u^2-44217*d*(43433*d)≠0 := by
    intro z
    have sq := (isSquare_iff_exists_sq _).mpr ⟨u,(sub_eq_zero.mp z).symm⟩
    dsimp [d] at sq
    rcases hd with h|h <;> rw [h] at sq <;> revert sq <;> decide +kernel
  have pos : 0<dup d u := S ▸ sq_pos_of_ne_zero (div_ne_zero nz (mul_ne_zero (by norm_num) yn))
  exact no_split h _ ⟨⟨pos,by linarith,by linarith⟩,(isSquare_iff_exists_sq _).mpr ⟨_,S⟩,
    (isSquare_iff_exists_sq _).mpr ⟨_,A⟩,(isSquare_iff_exists_sq _).mpr ⟨_,B⟩⟩

end Circle34225.Descent
