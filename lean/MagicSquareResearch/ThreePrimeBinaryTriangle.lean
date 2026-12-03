import MagicSquareResearch.ThreePrimeBinaryNamed

/-! The 123 class whose two corner phases multiply to an edge phase. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

private theorem sine_product {x a y b : ℚ} (C : x^2+a^2=1) (D : y^2+b^2=1)
    (an : a≠0) (bn : b≠0) (cn : x*b+y*a≠0) {s t : ℚ} (S : s^2=1) (T : t^2=1)
    (rel : x*b+y*a=s*a+t*b) : False := by
  have xn : x-t≠0 := by
    intro h; have := sub_eq_zero.mp h; rw [this,T] at C; nlinarith only [C,sq_pos_of_ne_zero an]
  have yn : y-s≠0 := by
    intro h; have := sub_eq_zero.mp h; rw [this,S] at D; nlinarith only [D,sq_pos_of_ne_zero bn]
  have F : 2*(x-t)*(y-s)*(t*y-s*x)=0 := by
    linear_combination -(x-t)^2*D+(y-s)^2*C + ((x-t)*b-(y-s)*a)*rel +
      (x-t)^2*S-(y-s)^2*T
  have H := (mul_eq_zero.mp F).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) xn) yn)
  have eq : y=s*t*x := by linear_combination t*H-y*T
  have cancel : b+s*t*a=0 := by
    apply (mul_eq_zero.mp (show (x-t)*(b+s*t*a)=0 by
      linear_combination rel-a*eq-s*a*T)).resolve_left xn
  apply cn
  linear_combination x*cancel+a*eq

private theorem triangle {W : Fin 4 → G} {L : ℤ} (Lp : 0<L) (n : ∀ i, normZ (W i)=L^2)
    (mul : W 1*star (W 0)=(L:G)*W 2)
    (layout : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (nz : ∀ j, offset (W j)≠0) : False := by
  let E := L^2
  have Epos : 0<E := sq_pos_of_pos Lp
  have pos : (E:ℚ)≠0 := by exact_mod_cast Epos.ne'
  let X (i : Fin 4) : ℚ := (((W i)^2).re:ℚ)/E
  let Y (i : Fin 4) : ℚ := ((offset (W i)):ℚ)/E
  have circle i : (X i)^2+(Y i)^2=1 := by
    have N : normZ ((W i)^2)=E^2 := by rw [normZ_pow,n i]
    change ((W i)^2).re^2+(offset (W i))^2=E^2 at N
    dsimp [X,Y]; field_simp; exact_mod_cast N
  have signed : X 0*Y 1-X 1*Y 0=Y 2 := by
    have H := congrArg (fun z : G => (z^2).im) mul
    simp only [mul_pow,←star_pow,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,←Int.cast_pow,
      Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,add_zero] at H
    dsimp only [X,Y,offset]
    field_simp [pos]
    exact_mod_cast (show ((W 0)^2).re*((W 1)^2).im-((W 1)^2).re*((W 0)^2).im=
      L^2*((W 2)^2).im by linear_combination H)
  have ny i : Y i≠0 := div_ne_zero (by exact_mod_cast nz i) pos
  obtain ⟨u,v,hu,hv,hc,_⟩ := layout
  have rel : ∃ s t : ℚ, s^2=1 ∧ t^2=1 ∧ Y 2=s*(-Y 0)+t*(Y 1) := by
    have K : PM (offset (W 2)) (offset (W 0)+offset (W 1)) ∨
        PM (offset (W 2)) (offset (W 0)-offset (W 1)) := by
      change PM u (offset (W 0)) at hu
      change PM v (offset (W 1)) at hv
      change PM (offset (W 2)) (u+v) at hc
      unfold PM at *; omega
    rcases K with (H|H)|(H|H)
    · exact ⟨-1,1,by norm_num,by norm_num,by simp [Y,H,add_div]⟩
    · exact ⟨1,-1,by norm_num,by norm_num,by simp [Y,H,add_div]; ring⟩
    · exact ⟨-1,-1,by norm_num,by norm_num,by simp [Y,H,sub_div]; ring⟩
    · exact ⟨1,1,by norm_num,by norm_num,by simp [Y,H,sub_div]; ring⟩
  obtain ⟨s,t,S,T,H⟩ := rel
  have val : X 0*Y 1+X 1*(-Y 0)=Y 2 := by linear_combination signed
  exact sine_product (by simpa using circle 0) (circle 1) (neg_ne_zero.mpr (ny 0)) (ny 1)
    (val ▸ ny 2) S T (val.trans H)


set_option maxHeartbeats 1400000 in
theorem triangle_excluded {A : Fin 3 → G} (B : Blocks A)
    (layout : let w := namedWord 3 A; Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)))
    (nz : ∀ j, offset (namedWord 3 A j)≠0) : False := by
  let W := namedWord 3 A
  have words : ∀ j i, namedDigit 3 j i=(![![1,2,0],![0,1,0],![0,0,1],![0,2,2]] : Matrix3) j i := by
    decide +kernel
  have mul : W 1*star (W 0)=((total A):G)*W 2 := by
    dsimp only [W,namedWord,value]
    simp only [words]
    change ((star (A 0))^2*(A 1*star (A 1))*(star (A 2))^2)*
      star ((A 0*star (A 0))*(A 1)^2*(star (A 2))^2)=
      ((total A):G)*((star (A 0))^2*(star (A 1))^2*(A 2*star (A 2)))
    simp only [total,Int.cast_mul,normZ_eq,Zsqrtd.norm_eq_mul_conj,star_mul,star_star,star_pow]
    ring
  exact triangle (mul_pos (mul_pos (by have := B.big 0; omega) (by have := B.big 1; omega))
    (by have := B.big 2; omega)) (fun _ => value_norm ..) mul layout nz

#print axioms triangle_excluded
end ThreePrimeResidual.Physical.Binary
