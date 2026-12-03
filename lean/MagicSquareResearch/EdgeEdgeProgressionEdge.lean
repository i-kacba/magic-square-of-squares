import MagicSquareResearch.EdgeEdgeProgressionCorner
import MagicSquareResearch.ThreePrimeBinaryComparison
import MagicSquareResearch.EdgeSevenDescent

/-! Doubling an edge. The two signs lead to distinct rational curve tests. -/
namespace GlobalQuartet.EdgeEdgeProgression

theorem positive_edge_line {x c y d : ℚ}
    (hu : x^2+c^2=1) (hv : y^2+d^2=1) (hx : x≠0) (hc : c≠0)
    (line : (4*x*c)*y+(2*(x^2-c^2)-1)*d=c) : False := by
  let A := 4*x*c
  let B := 2*(x^2-c^2)-1
  let k := A*d-B*y
  change A*y+B*d=c at line
  have K : k^2=1+7*c^2 := by
    calc k^2=(A^2+B^2)*(y^2+d^2)-(A*y+B*d)^2 := by dsimp [k]; ring
         _=1+7*c^2 := by rw [hv,line,mul_one]; dsimp [A,B]; linear_combination 4*(x^2+c^2)*hu
  have kz : k≠0 := by
    intro eq
    rw [eq] at K
    nlinarith only [K,sq_nonneg c]
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (7:ℚ)≠0) hc) hx) kz
  apply MagicSquareEdgeSeven.zero_ordinate (X:= -7*c^2) (Y:=7*c*x*k)
  calc (7*c*x*k)^2=49*c^2*x^2*k^2 := by ring
       _=49*c^2*(1-c^2)*(1+7*c^2) := by rw [show x^2=1-c^2 by linarith only [hu],K]
       _=(-7*c^2)*(-7*c^2-1)*(-7*c^2+7) := by ring

private theorem phase_mul_conj {x c : ℚ} (n : x^2+c^2=1) :
    phase x c*phase x (-c)=1 := by
  rw [phase_mul]
  have R : x*x-c*(-c)=1 := by linear_combination n
  have I : x*(-c)+c*x=0 := by ring
  rw [R,I]
  simp [phase]

private theorem line_quadratic {A B C y d : ℚ} (n : y^2+d^2=1) (line : A*y+B*d=C) :
    phase A (-B)*(phase y d)^2-((2*C:ℚ):ℂ)*phase y d+phase A B=0 := by
  have L : phase A (-B)*phase y d+phase A B*phase y (-d)=((2*C:ℚ):ℂ) := by
    rw [phase_mul,phase_mul]
    apply Complex.ext
    · have R : A*y-(-B)*d+(A*y-B*(-d))=2*C := by linear_combination 2*line
      simpa [Complex.add_re,phase_re] using congrArg (fun t : ℚ => (t:ℝ)) R
    · simp [Complex.add_im,phase_im]
      ring
  have K : phase y (-d)*phase y d=1 := by rw [mul_comm]; exact phase_mul_conj n
  linear_combination phase y d*L-phase A B*K

private theorem scaled_square {D A B p q : ℚ} (n : p^2+q^2=1) (pos : 0<D)
    (E : (D:ℂ)*(phase p q)^2=(phase A B)^2) : ∃ k : ℚ, k^2=D := by
  have H : (phase A B*phase p (-q))^2=(D:ℂ) := by
    rw [mul_pow,←E,mul_assoc,←mul_pow,phase_mul_conj n,one_pow,mul_one]
  let r := A*p-B*(-q)
  let s := A*(-q)+B*p
  rw [phase_mul] at H
  change (phase r s)^2=(D:ℂ) at H
  rw [phase_sq] at H
  have R := congrArg Complex.re H
  have I := congrArg Complex.im H
  have R' : r^2-s^2=D := by
    have H : ((r^2-s^2:ℚ):ℝ)=(D:ℝ) := by simpa [phase_re] using R
    exact_mod_cast H
  have I' : 2*r*s=0 := by
    have H : ((2*r*s:ℚ):ℝ)=0 := by simpa [phase_im] using I
    exact_mod_cast H
  have r0 : r≠0 := by
    intro eq
    rw [eq] at R'
    nlinarith only [R',pos,sq_nonneg s]
  have s0 : s=0 := (mul_eq_zero.mp I').resolve_left (mul_ne_zero (by decide) r0)
  exact ⟨r,by simpa [s0] using R'⟩

private theorem half_reflect {x c : ℚ} (h : RationalHalf (phase x c)) :
    RationalHalf (phase (-x) c) := by
  obtain ⟨p,q,n,R,I⟩ := half_coordinates h
  refine ⟨q,p,by nlinarith only [n],?_⟩
  rw [phase_sq,R,I]
  congr 1 <;> ring

private theorem half_mul {U V : ℂ} (hU : RationalHalf U) (hV : RationalHalf V) :
    RationalHalf (U*V) := by
  obtain ⟨p,q,n,E⟩ := hU
  obtain ⟨r,s,N,F⟩ := hV
  refine ⟨p*r-q*s,p*s+q*r,?_,?_⟩
  · linear_combination (r^2+s^2)*n+N
  · rw [E,F,←mul_pow,phase_mul]

/-- The negative product sign for a doubled edge is excluded by the collision
curve. The two rational half angles force the squared length of the normal
to the chord to be a rational square. -/
theorem negative_edge_line {x c y d : ℚ}
    (hu : x^2+c^2=1) (hv : y^2+d^2=1) (hx : x≠0) (hc : c≠0)
    (hU : RationalHalf (phase x c)) (hV : RationalHalf (phase y d))
    (distinct : |c|≠|d|)
    (line : (4*x*c)*y+(2*(x^2-c^2)+1)*d= -c) : False := by
  let A := 4*x*c
  let B := 2*(x^2-c^2)+1
  let V := phase y d
  let W := phase (-x) c
  let L := phase A B
  let Lbar := phase A (-B)
  let D := A^2+B^2
  change A*y+B*d= -c at line
  have other : A*(-x)+B*c= -c := by dsimp [A,B]; linear_combination -2*c*hu
  have VQ := line_quadratic hv line
  have WQ := line_quadratic (by simpa using hu : (-x)^2+c^2=1) other
  change Lbar*V^2-((2*(-c):ℚ):ℂ)*V+L=0 at VQ
  change Lbar*W^2-((2*(-c):ℚ):ℂ)*W+L=0 at WQ
  have apart : V≠W := by
    intro E
    have I := congrArg Complex.im E
    simp only [V,W,phase_im] at I
    have i : d=c := by exact_mod_cast I
    exact distinct (by rw [i])
  have sum : Lbar*(V+W)-((2*(-c):ℚ):ℂ)=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr apart)
    linear_combination VQ-WQ
  have prod : Lbar*(V*W)=L := by linear_combination V*sum-VQ
  have LL : L*Lbar=(D:ℂ) := by
    dsimp [D,L,Lbar]
    rw [phase_mul]
    have R : A*A-B*(-B)=A^2+B^2 := by ring
    have I : A*(-B)+B*A=0 := by ring
    rw [R,I]
    simp [phase]
  have identity : (D:ℂ)*(V*W)=L^2 := by rw [←LL,mul_assoc,prod,pow_two]
  obtain ⟨p,q,hn,half⟩ := half_mul hV (half_reflect hU)
  change V*W=(phase p q)^2 at half
  rw [half] at identity
  have normD : D=1+8*x^2 := by dsimp [D,A,B]; linear_combination 4*(x^2+c^2)*hu
  have Dpos : 0<D := by rw [normD]; positivity
  obtain ⟨k,K⟩ := scaled_square hn Dpos identity
  exact ThreePrimeResidual.Physical.Binary.simultaneous (x:=c) (y:=x) hc hx
    (a:=1) (b:=k) (by linarith only [hu]) (by linarith only [K,normD,hu])

private theorem re_nonzero {x c : ℚ} (h : RationalHalf (phase x c)) : x≠0 := by
  intro E
  obtain ⟨r,s,n,X,_⟩ := half_coordinates h
  have R : (2*r)^2=2 := by rw [E] at X; nlinarith only [X,n]
  have square : IsSquare (2:ℚ) := (isSquare_iff_exists_sq _).mpr ⟨2*r,R.symm⟩
  norm_num at square

/-- A doubled edge and the other edge cannot project to the corner average. -/
theorem edge_squared {U V : ℂˣ} {c d : ℚ}
    (u : Projects U c) (v : Projects V d)
    (hu : RationalHalf (U:ℂ)) (hv : RationalHalf (V:ℂ))
    (hc : c≠0) (distinct : |c|≠|d|) : ¬Projects (U^2*V) ((c+d)/2) := by
  intro P
  have PI : |((U^2*V:ℂˣ):ℂ).im|=(|(c+d)/2|:ℚ) := by
    obtain ⟨Z,_,we|we⟩ := P <;> simp [we,phase_im]
  obtain ⟨x,n,ue⟩ := u
  obtain ⟨y,N,ve⟩ := v
  have hU := half_of_representative hu ue
  have hV := half_of_representative hv ve
  have im : ((phase x c)^2*phase y d).im=
      (((x^2-c^2)*d+(2*x*c)*y:ℚ):ℝ) := by rw [phase_sq,phase_mul,phase_im]
  have eq : |(x^2-c^2)*d+(2*x*c)*y|=|(c+d)/2| := by
    rcases ue with ue|ue <;> rcases ve with ve|ve <;>
      simp only [Units.val_mul,Units.val_pow_eq_pow_val,ue,ve,neg_sq,mul_neg,
        Complex.neg_im,abs_neg,im,←Rat.cast_abs] at PI <;> exact_mod_cast PI
  rcases abs_eq_abs.mp eq with E|E
  · exact positive_edge_line n N (re_nonzero hU) hc (by linear_combination 2*E)
  · exact negative_edge_line n N (re_nonzero hU) hc hU hV distinct (by linear_combination 2*E)

#print axioms positive_edge_line
#print axioms negative_edge_line
#print axioms edge_squared
end GlobalQuartet.EdgeEdgeProgression
