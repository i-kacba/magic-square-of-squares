import MagicSquareResearch.Ratio120DescentClasses
import MagicSquareResearch.Ratio120DescentTranslate

/-! Explicit descent excludes the fixed-offset lift with square abscissa. -/
namespace MagicSquares.Witness.OffsetRatio
namespace Fixed120

private theorem to_dual {x y p : ℚ} (hp : x=p^2) (hp0 : p ≠ 0) (hy : fixedE x y) :
    ∃ z w : ℚ, z ≠ 0 ∧ w^2=z*(z+2401)*(z+83521) ∧
      x-14400=(z+14161)^2/(4*z) ∧ x-28561=(z-14161)^2/(4*z) := by
  unfold fixedE at hy
  let z := (4*x-85922+4*y/p)/2
  have hdisc : (4*y/p)^2=(4*x-85922)^2-4*14161^2 := by
    rw [div_pow,mul_pow,hy,← hp]
    have hx : x ≠ 0 := hp ▸ pow_ne_zero _ hp0
    field_simp
    ring
  have hq : z^2-(4*x-85922)*z+14161^2=0 := by
    dsimp [z]
    linear_combination hdisc/4
  have hz : z ≠ 0 := by intro e; norm_num [e] at hq
  refine ⟨z,2*p*z,hz,?_,?_,?_⟩
  · rw [mul_pow,mul_pow,← hp]
    linear_combination -z*hq
  all_goals
    field_simp
    linear_combination -hq

private theorem split_of_roots {x p q r : ℚ} (hp : x=p^2)
    (hq : x-14400=q^2) (hr : x-28561=r^2) (hn : r ≠ 0) : Split x := by
  refine ⟨?_,(isSquare_iff_exists_sq _).mpr ⟨p,hp⟩,
    (isSquare_iff_exists_sq _).mpr ⟨q,hq⟩,(isSquare_iff_exists_sq _).mpr ⟨r,hr⟩⟩
  linarith only [hr,sq_pos_of_ne_zero hn]

/-- Every square abscissa with nonzero ordinate admits a split representative
with the same doubled abscissa. -/
theorem split_representative {x y : ℚ} (hy0 : y ≠ 0) (hy : fixedE x y)
    (hs : IsSquare x) : ∃ u : ℚ, Split u ∧ Dup u = Dup x := by
  have hprod : x*(x-14400)*(x-28561) ≠ 0 := hy ▸ pow_ne_zero _ hy0
  obtain ⟨hl, hb⟩ := mul_ne_zero_iff.mp hprod
  obtain ⟨hx, ha⟩ := mul_ne_zero_iff.mp hl
  obtain ⟨p,hp⟩ := hs.exists_sq
  have hp0 : p ≠ 0 := fun h => hx (by simp [hp,h])
  obtain ⟨z,w,hz,hw,za,zb⟩ := to_dual hp hp0 hy
  obtain ⟨t,ht,sgn⟩ := dual_classes hz hw
  let q := (z+14161)/(2*t)
  let r := (z-14161)/(2*t)
  rcases sgn with he | he
  · have hq : x-14400=q^2 := by
      rw [za]
      dsimp [q]
      rw [he]
      field_simp
      ring
    have hr : x-28561=r^2 := by
      rw [zb]
      dsimp [r]
      rw [he]
      field_simp
      ring
    exact ⟨x,split_of_roots hp hq hr (fun e => hb (by simp [hr,e])),rfl⟩
  · have hq : x-14400= -q^2 := by
      rw [za]
      dsimp [q]
      rw [he]
      field_simp
      ring
    have hr : x-28561= -r^2 := by
      rw [zb]
      dsimp [r]
      rw [he]
      field_simp
      ring
    have q0 : q ≠ 0 := fun e => ha (by simp [hq,e])
    have split : Split (14400*28561/x) := by
      refine split_of_roots (p := (120*169)/p) (q := 120*r/p) (r := 169*q/p) ?_ ?_ ?_
        (div_ne_zero (mul_ne_zero (by norm_num) q0) hp0)
      · rw [hp]
        field_simp
        ring
      · rw [show (14400*28561/x : ℚ)-14400 = -14400*(x-28561)/x by field_simp; ring,hr,hp]
        field_simp
        ring
      · rw [show (14400*28561/x : ℚ)-28561 = -28561*(x-14400)/x by field_simp; ring,hq,hp]
        field_simp
        ring
    exact ⟨_,split,dup_inversion hx ha hb⟩

private theorem positive_root {x : ℚ} (hx : 0 < x) (h : IsSquare x) :
    ∃ p : ℚ, 0 < p ∧ x=p^2 := by
  obtain ⟨r,hr⟩ := h.exists_sq
  have hn : r ≠ 0 := fun e => hx.ne' (by simp [hr,e])
  exact ⟨|r|,abs_pos.mpr hn,by rwa [sq_abs]⟩

private theorem halve_split {x : ℚ} (hx : Split x) :
    ∃ u y : ℚ, 28561 < u ∧ 0 < y ∧ fixedE u y ∧ Dup u = x := by
  obtain ⟨hB,sx,sA,sB⟩ := hx
  obtain ⟨p,pp,hp⟩ := positive_root (by linarith) sx
  obtain ⟨q,pq,hq⟩ := positive_root (by linarith) sA
  obtain ⟨r,pr,hr⟩ := positive_root (sub_pos.mpr hB) sB
  let u := (p+q)*(p+r)
  let y := u*(q+r)
  have ua : u-14400=(q+p)*(q+r) := by dsimp [u]; linear_combination hq-hp
  have ub : u-28561=(r+p)*(r+q) := by dsimp [u]; linear_combination hr-hp
  have up : 28561 < u := by
    apply sub_pos.mp
    rw [ub]
    positivity
  have yp : 0 < y := by dsimp [y,u]; positivity
  have he : fixedE u y := by unfold fixedE; rw [ua,ub]; dsimp [u,y]; ring
  have da : p^2-q^2=14400 := by linarith only [hp,hq]
  have db : p^2-r^2=28561 := by linarith only [hp,hr]
  have dn : u^2-14400*28561=2*p*y := by
    calc
      _ = u^2-(p^2-q^2)*(p^2-r^2) := by rw [da,db]
      _ = _ := by dsimp [u,y]; ring
  refine ⟨u,y,up,yp,he,?_⟩
  have hd : 4*u*(u-14400)*(u-28561)=4*y^2 := by
    unfold fixedE at he
    linear_combination -4*he
  rw [Dup,dn,hd,hp]
  field_simp [yp.ne']
  ring

private theorem smaller_split {x : ℚ} (hx : Split x) :
    ∃ u : ℚ, Split u ∧ Depth u < Depth x := by
  obtain ⟨h,y,hh,hy,hcurve,hd⟩ := halve_split hx
  rcases base_classes (by linarith : 0 < h) hcurve with hs | ⟨p,hp⟩
  · obtain ⟨u,hu,ue⟩ := split_representative hy.ne' hcurve hs
    refine ⟨u,hu,?_⟩
    have d := (dup_depth hu).2
    rwa [ue,hd] at d
  · have hne : h ≠ 48672 := by
      intro he
      rw [he,show Dup 48672=28561 by norm_num [Dup]] at hd
      linarith only [hd,hx.1]
    obtain ⟨z,w,hs,hzw,hw,prod⟩ := translate_four hh hne hp hcurve hy.ne'
    obtain ⟨u,hu,ue⟩ := split_representative hw hzw hs
    refine ⟨u,hu,?_⟩
    have d := (dup_depth hu).2
    rwa [ue,← depth_of_product prod,hd] at d

theorem no_split (x : ℚ) : ¬ Split x := by
  intro hx
  let P (n : ℕ) := ∃ x : ℚ, Split x ∧ Depth x = n
  have hP : ∃ n, P n := ⟨_,x,hx,rfl⟩
  classical
  obtain ⟨a,ha,eq⟩ := Nat.find_spec hP
  obtain ⟨u,hu,hlt⟩ := smaller_split ha
  rw [eq] at hlt
  exact (not_lt_of_ge (Nat.find_min' hP ⟨u,hu,rfl⟩)) hlt

end Fixed120

/-- At the fixed offset, a rational point with square abscissa has zero ordinate. -/
theorem fixed_square_ordinate_zero {X Y : ℚ} (hs : IsSquare X) (h : fixedE X Y) : Y = 0 := by
  by_contra hn
  obtain ⟨u,hu,_⟩ := Fixed120.split_representative hn h hs
  exact Fixed120.no_split u hu

/-- The fixed-offset lift at 120/169 is impossible. -/
theorem no_fixed_lift {u y : ℚ} (hu : 0 < u) (hz : u < 120/169)
    (h₁ : IsSquare (1+u)) (h₂ : IsSquare (1-u)) : (u/(120/169))^2+y^2 ≠ 1 := by
  intro he
  obtain ⟨X,Y,xp,xl,xs,hxy⟩ := fixed_curve_of_ratio hu hz h₁ h₂ he
  have hY := fixed_square_ordinate_zero xs hxy
  unfold fixedE at hxy
  have hp : 0 < X*(X-14400)*(X-28561) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg xp (by linarith)) (by linarith)
  rw [hY] at hxy
  linarith only [hp,hxy]

#print axioms Fixed120.split_representative
#print axioms Fixed120.no_split
#print axioms fixed_square_ordinate_zero
#print axioms no_fixed_lift

end MagicSquares.Witness.OffsetRatio
