import MagicSquareResearch.ThreePrimeBinaryFamily
import MagicSquareResearch.ThreePrimeBinaryQuartic
import MagicSquareResearch.ThreePrimeBinaryComparison

/-! The three shifted midpoint configurations whose doubled term is an endpoint. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

private theorem slope {a b x y k m : ℚ} (bb : b≠0) (xx : x≠0) (yy : y≠0)
    (C : a^2+b^2=k^2) (D : x^2+y^2=m^2) (s t : ℚ) (S : s=1 ∨ s= -1) (T : t=1 ∨ t= -1)
    (H : 2*(a*(2*x*y)+b*(x^2-y^2))=s*b*(x^2+y^2) + t*(b*(x^2-y^2)-a*(2*x*y))) : False := by
  let c := x^2-y^2
  let d := 2*x*y
  let e := x^2+y^2
  let l := (2-t)*c-s*e
  let f := (2+t)*d
  let W := f*k/b
  have E : b*l= -a*f := by dsimp [l,c,e,f,d]; linear_combination H
  have sq : W^2=l^2+f^2 := by
    dsimp only [W]; field_simp
    linear_combination -f^2*C-(b*l-a*f)*E
  dsimp only [l,c,e,f,d] at sq
  rcases S with rfl|rfl <;> rcases T with rfl|rfl
  · apply simultaneous yy xx (a:=m) (by linarith) (b:=W/(2*y))
    field_simp; linear_combination -sq
  · have Z := Quartic.quartic_zero (t:=y/x) (w:=W/(2*x^2)) (by field_simp; linear_combination sq)
    exact (div_ne_zero yy xx) Z
  · apply simultaneous xx yy D (b:=W/(2*x))
    field_simp; linear_combination -sq
  · have Z := Quartic.quartic_zero (t:=x/y) (w:=W/(2*y^2)) (by field_simp; linear_combination sq)
    exact ((div_ne_zero xx yy) Z).elim

private theorem endpoint {A B : G} (pA : EFEComposite.Primitive A) (pB : EFEComposite.Primitive B)
    (oA : Odd (normZ A)) (oB : Odd (normZ B)) (a : 1<normZ A) (b : 1<normZ B)
    (H : MidRelation 2 (offset ((A*B)^2)) (offset (A^2*(normZ B:G))) (offset ((A*star B)^2))) : False := by
  let U := A^4
  let T := B^2
  have C : U.re^2+U.im^2=((normZ A)^2)^2 := by change normZ (A^4)=_; rw [normZ_pow]; ring
  have D : T.re^2+T.im^2=(normZ B)^2 := normZ_pow B 2
  obtain ⟨_,bb⟩ := EFEComposite.pow_off_axes pA oA a (by decide : 0<4)
  obtain ⟨xx,yy⟩ := EFEComposite.pow_off_axes pB oB b (by decide : 0<2)
  have coordinates : ((A*B)^2)^2=U*T^2 ∧ ((A*star B)^2)^2=U*(star T)^2 := by
    dsimp [U,T]; rw [star_pow]; constructor <;> ring
  have base : offset (A^2*(normZ B:G))=U.im*(T.re^2+T.im^2) := by
    rw [D]; simp only [offset,mul_pow,←pow_mul,U,←Int.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,mul_zero,zero_add]
  have plus : offset ((A*B)^2)=U.re*(2*T.re*T.im)+U.im*(T.re^2-T.im^2) := by
    unfold offset; rw [coordinates.1]; simp [pow_two,Zsqrtd.im_mul,Zsqrtd.re_mul]; ring
  have minus : offset ((A*star B)^2)=U.im*(T.re^2-T.im^2)-U.re*(2*T.re*T.im) := by
    unfold offset; rw [coordinates.2]; simp [pow_two,Zsqrtd.im_mul,Zsqrtd.re_mul,Zsqrtd.im_star,Zsqrtd.re_star]; ring
  unfold MidRelation PM at H
  rw [plus,minus,base] at H
  have h (s t : ℤ) (S : s=1 ∨ s= -1) (T' : t=1 ∨ t= -1)
      (rel : 2*(U.re*(2*T.re*T.im)+U.im*(T.re^2-T.im^2))=
        s*U.im*(T.re^2+T.im^2)+t*(U.im*(T.re^2-T.im^2)-U.re*(2*T.re*T.im))) : False := by
    apply slope (a:=(U.re:ℚ)) (b:=(U.im:ℚ)) (x:=(T.re:ℚ)) (y:=(T.im:ℚ)) (k:=((normZ A:ℤ):ℚ)^2)
      (m:=((normZ B:ℤ):ℚ)) (by exact_mod_cast bb) (by exact_mod_cast xx) (by exact_mod_cast yy)
      (by exact_mod_cast C) (by exact_mod_cast D) s t (by exact_mod_cast S) (by exact_mod_cast T')
    exact_mod_cast rel
  rcases H with (H|H)|(H|H)
  · apply h 1 1 (by decide) (by decide); linarith
  · apply h (-1) (-1) (by decide) (by decide); linarith
  · apply h 1 (-1) (by decide) (by decide); linarith
  · apply h (-1) 1 (by decide) (by decide); linarith

def endpointNames : List (Fin 28) := [4,9,13]
private def corner (n : Fin 28) : Fin 4 := if n=9 then 0 else 1
private def step (n : Fin 28) : Vector := fun i =>
  if namedDigit n 2 i=1 then namedDigit n (corner n) i else 1

set_option maxHeartbeats 0 in
private theorem frames : ∀ n : Fin 28, n∈endpointNames → let u := namedDigit n 2; let v := step n
    (∀ i, u i=1 ↔ v i≠1) ∧ (∃ i, u i≠1) ∧ (∃ i, v i≠1) ∧
    namedDigit n (corner n)=combine u v ∧ namedDigit n 3=combine u (rev true v) := by decide +kernel

theorem three_endpoint_excluded (n : Fin 28) (mem : n∈endpointNames) {A : Fin 3 → G} (B : Blocks A)
    (lay : let w := namedWord n A; Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) : False := by
  obtain ⟨parted,u,v,P,Q⟩ := frames n mem
  obtain ⟨pu,ou,bu⟩ := grouped_properties B (namedDigit n 2) u
  obtain ⟨pv,ov,bv⟩ := grouped_properties B (step n) v
  obtain ⟨base,plus,minus⟩ := products A parted
  apply endpoint pu pv ou ov bu bv
  rw [←plus,←minus,←base,←P,←Q]
  change MidRelation 2 (offset (namedWord n A (corner n))) (offset (namedWord n A 2)) (offset (namedWord n A 3))
  obtain ⟨x,y,h0,h1,h2,h3⟩ := lay
  unfold corner; split <;> unfold MidRelation PM at * <;> omega

#print axioms three_endpoint_excluded
end ThreePrimeResidual.Physical.Binary
