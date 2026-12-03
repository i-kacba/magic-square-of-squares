import MagicSquareResearch.ThreePrimeBinaryComparison

/-! A finite endpoint for the order-free height argument of Schwarz §16. -/
namespace ThreePrimeResidual.Physical.Binary.Last

private def quarticValue (x y : ℤ) (realRow : Bool) : ℤ :=
  let T := (x^2+y^2)^2
  let C := (x^2-y^2)^2
  let D := (2*x*y)^2
  if realRow then C*T^2+D*(5*D-3*C)^2 else D*T^2+C*(5*C-3*D)^2

private theorem possibilities : ∀ (i j : Fin 5) (realRow : Bool),
    let x := (i.val:ℤ); let y := (j.val:ℤ)
    x≠0 → y≠0 → x^2+y^2<20 → (x^2+y^2)%2=1 →
    let F := quarticValue x y realRow
    F=50569 ∨ F=10081 ∨ F=60621625 ∨ F=6469009 ∨ F=26857825 ∨ F=201205369 := by
  decide +kernel

private theorem between {w N : ℤ} (k : ℤ) (kp : 0≤k) (a : k^2<N) (b : N<(k+1)^2) (e : w^2=N) : False := by
  have up : |w|<k+1 := abs_lt_of_sq_lt_sq (by rwa [e]) (by omega)
  have low : k < |w| := by
    by_contra! h
    have H := (sq_le_sq₀ (abs_nonneg w) kp).mpr h
    rw [sq_abs,e] at H
    omega
  omega

theorem endpoint {z q : G} (odd : Odd (normZ z)) (small : normZ z<20)
    (zaxis : (z^2).im≠0) (b : ℤ) (k : ℤ)
    (E : let u := z^2
         let C := if b=1 then u.re else u.im
         let D := if b=1 then u.im else u.re
         k^2*normZ (q^4)=C^2*(normZ u)^2+D^2*(5*D^2-3*C^2)^2) : False := by
  let x := z.re.natAbs
  let y := z.im.natAbs
  have absx : (x:ℤ)=|z.re| := Int.natCast_natAbs _
  have absy : (y:ℤ)=|z.im| := Int.natCast_natAbs _
  have rx : (x:ℤ)^2=z.re^2 := by rw [absx,sq_abs]
  have ry : (y:ℤ)^2=z.im^2 := by rw [absy,sq_abs]
  have nu : (x:ℤ)^2+(y:ℤ)^2=normZ z := by rw [rx,ry]; rfl
  have bx : x<5 := by
    by_contra! big
    have big' : (5:ℤ)≤x := by exact_mod_cast big
    nlinarith only [nu,small,mul_nonneg (show 0≤(x:ℤ)-5 by omega) (show 0≤(x:ℤ)+5 by omega),sq_nonneg (y:ℤ)]
  have by' : y<5 := by
    by_contra! big
    have big' : (5:ℤ)≤y := by exact_mod_cast big
    nlinarith only [nu,small,mul_nonneg (show 0≤(y:ℤ)-5 by omega) (show 0≤(y:ℤ)+5 by omega),sq_nonneg (x:ℤ)]
  have im : (z^2).im=2*z.re*z.im := by simp [pow_two,Zsqrtd.im_mul]; ring
  have re : (z^2).re=z.re^2-z.im^2 := by simp [pow_two,Zsqrtd.re_mul]; ring
  have xi : (x:ℤ)≠0 := by
    intro e
    have r0 : z.re=0 := by simpa [absx] using e
    exact zaxis (by simp [im,r0])
  have yi : (y:ℤ)≠0 := by
    intro e
    have i0 : z.im=0 := by simpa [absy] using e
    exact zaxis (by simp [im,i0])
  have r2 : (z^2).re^2=((x:ℤ)^2-(y:ℤ)^2)^2 := by rw [re,rx,ry]
  have i2 : (z^2).im^2=(2*(x:ℤ)*(y:ℤ))^2 := by rw [im]; simp only [mul_pow,rx,ry]
  have odd' : ((x:ℤ)^2+(y:ℤ)^2)%2=1 := by rw [nu]; exact Int.odd_iff.mp odd
  let t := decide (b=1)
  have rows := possibilities ⟨x,bx⟩ ⟨y,by'⟩ t xi yi (by rwa [nu]) odd'
  dsimp only at rows
  have val : (k*(normZ q)^2)^2=quarticValue x y t := by
    dsimp only at E
    rw [normZ_pow q,normZ_pow z] at E
    unfold quarticValue
    rw [nu]
    dsimp [t]
    by_cases h : b=1 <;> simp [h,r2,i2] at E ⊢ <;>
      linear_combination E
  rcases rows with h|h|h|h|h|h <;> rw [h] at val
  · exact between 224 (by decide) (by decide) (by decide) val
  · exact between 100 (by decide) (by decide) (by decide) val
  · exact between 7785 (by decide) (by decide) (by decide) val
  · exact between 2543 (by decide) (by decide) (by decide) val
  · exact between 5182 (by decide) (by decide) (by decide) val
  · exact between 14184 (by decide) (by decide) (by decide) val

#print axioms endpoint
end ThreePrimeResidual.Physical.Binary.Last

