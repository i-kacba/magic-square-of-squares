import MagicSquareResearch.TwoPrimeCenterShapes
import MagicSquareResearch.NoncongruentAxisFermat

/-! A balanced exceptional edge is incompatible with the common extreme corners. -/
namespace TwoPrimeCenter

open ThreePrimeResidual MagicSquareCenter ThreePrimeResidual.Physical FullPrime

private theorem abs_double (n : ℤ) : |2*n|=2*|n| := by rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)]

private theorem edge_magnitudes {x y u v : ℤ}
    (h : |x|=|u+v|) (h' : |y|=|u-v|) :
    (|x+y|=2*|u| ∨ |x+y|=2*|v|) ∧ (|x-y|=2*|u| ∨ |x-y|=2*|v|) := by
  rcases abs_eq_abs.mp h with h|h <;> rcases abs_eq_abs.mp h' with h'|h'
  · constructor
    · left; rw [h,h',show u+v+(u-v)=2*u by ring,abs_double]
    · right; rw [h,h',show u+v-(u-v)=2*v by ring,abs_double]
  · constructor
    · right; rw [h,h',show u+v+(-(u-v))=2*v by ring,abs_double]
    · left; rw [h,h',show u+v-(-(u-v))=2*u by ring,abs_double]
  · constructor
    · right; rw [h,h',show -(u+v)+(u-v)=-(2*v) by ring,abs_neg,abs_double]
    · left; rw [h,h',show -(u+v)-(u-v)=-(2*u) by ring,abs_neg,abs_double]
  · constructor
    · left; rw [h,h',show -(u+v)+(-(u-v))=-(2*u) by ring,abs_neg,abs_double]
    · right; rw [h,h',show -(u+v)-(-(u-v))=-(2*v) by ring,abs_neg,abs_double]

private theorem odd_square_re {z : G} (h : Odd (normZ z)) : Odd (z^2).re := by
  obtain ⟨m,hm⟩ := h
  have H : z.re^2+z.im^2=2*m+1 := hm
  refine ⟨m-z.im^2,?_⟩
  simp only [pow_two,Zsqrtd.re_mul]
  nlinarith only [H]

private theorem prime_coord {q : ℕ} (hq : q.Prime) {B : G}
    (Bprim : EFEComposite.Primitive B) (hn : (q:ℤ)∣normZ B) : ¬(q:ℤ)∣B.im := by
  intro hi
  have h := dvd_sub hn (pow_dvd_pow_of_dvd hi 2 |> fun H =>
    (dvd_pow_self (q:ℤ) (by decide : (2:ℕ)≠0)).trans H)
  have he : normZ B-B.im^2=B.re^2 := by simp only [normZ]; ring
  rw [he] at h
  have hr := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h
  apply hq.not_dvd_one
  rw [←Bprim.gcd_eq_one]
  exact Nat.dvd_gcd (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp hi)

private theorem balanced_impossible {q l : ℕ}
    (hq : q.Prime) (qodd : q%2=1) (hl : l≠0) {A B : G} {P : ℤ}
    (P0 : 0<P) (NA : normZ A=P^4) (NB : normZ B=((q:ℤ)^l)^4)
    (Aodd : Odd A.re) (Ai : A.im≠0) (Bprim : EFEComposite.Primitive B)
    (upper : P^2<3*((q:ℤ)^l)^2)
    (edge : ((q:ℤ)^l)^2*|A.im|=2*(|A.im| * |B.re|) ∨
      ((q:ℤ)^l)^2*|A.im|=2*(|A.re| * |B.im|)) : False := by
  let Q := (q:ℤ)^l
  have qp := StageTwo.positive_prime hq
  have Qp : 0<Q := by dsimp [Q]; positivity
  have Qodd : Odd (Q^2) := ((StageTwo.odd_prime qodd).pow (n:=l)).pow
  rcases edge with equal|equal
  · have K : Q^2=2*|B.re| := by
      apply mul_left_cancel₀ (abs_pos.mpr Ai).ne'
      change Q^2*|A.im|=2*(|A.im| * |B.re|) at equal
      linear_combination equal
    obtain ⟨m,hm⟩ := Qodd
    omega
  · have qdiv : (q:ℤ)∣normZ B := by rw [NB,←pow_mul]; exact dvd_pow_self _ (by omega)
    have h := prime_coord hq Bprim qdiv
    have qC : IsCoprime ((q:ℤ)) |B.im| := (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr
      (by rwa [dvd_abs])
    have q2 := Int.isCoprime_two_right.mpr (StageTwo.odd_prime qodd)
    have both : IsCoprime (Q^2) (2*|B.im|) := (q2.mul_right qC).pow_left.pow_left
    have dv : Q^2∣(2*|B.im|)*|A.re| := ⟨|A.im|,by
      change Q^2*|A.im|=2*(|A.re| * |B.im|) at equal
      rw [equal]; ring⟩
    obtain ⟨m,hm⟩ := both.dvd_of_dvd_mul_left dv
    have AN : A.re^2+A.im^2=P^4 := NA
    have cap : |A.re|<P^2 := by
      by_contra! hle
      have aux := mul_nonneg (sub_nonneg.mpr hle) (show 0≤ |A.re|+P^2 by positivity)
      nlinarith only [aux,AN,sq_abs A.re,sq_pos_of_ne_zero Ai]
    have am : A.re≠0 := by
      intro h
      rw [h] at Aodd
      exact (by decide : ¬Odd (0:ℤ)) Aodd
    have mpos : 0 < m := by
      apply (mul_pos_iff_of_pos_left (show 0 < Q^2 by positivity)).mp
      rw [←hm]; exact abs_pos.mpr am
    have msmall : m < 3 := by
      apply lt_of_mul_lt_mul_left (a:=Q^2) _ (by positivity)
      rw [←hm,mul_comm (Q^2) 3]
      exact cap.trans upper
    have m1 : m=1 := by
      by_contra! no
      have m2 : m=2 := by omega
      rw [m2,mul_comm] at hm
      have H : |A.re|=|2*Q^2| := by rw [abs_of_nonneg (show 0≤2*Q^2 by positivity),hm]
      obtain ⟨n,hn⟩ := Aodd
      rcases abs_eq_abs.mp H with H|H <;> omega
    rw [m1,mul_one] at hm
    have sq := congrArg (fun t : ℤ => t^2) hm
    rw [sq_abs] at sq
    have E : A.im^2=P^4-Q^4 := by nlinarith only [AN,sq]
    have LT : Q^4<P^4 := by linarith only [sq_pos_of_ne_zero Ai,E]
    apply MagicSquareNoncongruentAxis.fourth_power_difference_not_square
      (a:=(Q:ℚ)) (b:=(P:ℚ)) (by exact_mod_cast Qp.ne') (by exact_mod_cast LT)
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨(A.im:ℚ),by exact_mod_cast E.symm⟩

private theorem scaled_im (z : G) (s : ℤ) : (z*(s:G)).im=z.im*s := by
  simp [Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast]

variable {p q k l : ℕ} {x y : ℤ}

/-- If both exceptions lie on edges, the second block cannot be balanced. -/
theorem balanced_edge_excluded (hp : p.Prime) (hq : q.Prime) (hl : l≠0)
    (S : Encoding p q k l x y) (hk : k≠0) {i j : Fin 4} (ij : i≠j)
    (iE : ¬Regular k (S.pIndex i)) (jE : ¬Regular l (S.qIndex j))
    (iEdge : 2 ≤ i.val) (jEdge : 2 ≤ j.val) (balanced : S.qIndex j=l) : False := by
  let A := S.extremeP
  let B := S.extremeQ
  let P := (p:ℤ)^k
  let Q := (q:ℤ)^l
  let u := A.im*B.re
  let v := A.re*B.im
  have pp := StageTwo.positive_prime hp
  have qp := StageTwo.positive_prime hq
  have pOdd : p%2=1 := by have := S.p4; omega
  have qOdd : q%2=1 := by have := S.q4; omega
  have regP (t : Fin 4) (ne : t≠i) : Regular k (S.pIndex t) := by
    by_contra h
    exact ne (S.pOne t i h iE)
  have regQ (t : Fin 4) (ne : t≠j) : Regular l (S.qIndex t) := by
    by_contra h
    exact ne (S.qOne t j h jE)
  have form (t : Fin 4) (corner : t.val<2) : |directions x y t|=|u+v| ∨
      |directions x y t|=|u-v| := by
    have S' := extreme_shape S t (regP t (by intro e; have K := congrArg Fin.val e; omega)) (regQ t (by intro e; have K := congrArg Fin.val e; omega))
    simpa [A,B,u,v,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,add_comm,sub_eq_add_neg] using S'
  have pairs : (|x|=|u+v| ∧ |y|=|u-v|) ∨ (|y|=|u+v| ∧ |x|=|u-v|) := by
    have a := form 0 (by decide)
    have b := form 1 (by decide)
    change |x|=|u+v| ∨ |x|=|u-v| at a
    change |y|=|u+v| ∨ |y|=|u-v| at b
    have ne : |x|≠|y| := fun h => (by decide : (0:Fin 4)≠1) (S.distinct h)
    rcases a with a|a <;> rcases b with b|b
    · exact (ne (a.trans b.symm)).elim
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact (ne (a.trans b.symm)).elim
  have edge : |directions x y j|=2*|u| ∨ |directions x y j|=2*|v| := by
    have edges (x y : ℤ) (a : |x|=|u+v|) (b : |y|=|u-v|) := edge_magnitudes a b
    rcases pairs with ⟨a,b⟩|⟨a,b⟩
    · have h := edges x y a b
      fin_cases j <;> simp_all [directions]
    · have h := edges y x a b
      fin_cases j <;> simp_all [directions,add_comm,abs_sub_comm]
  have bal : block S.b l (S.qIndex j)=(Q:G) := by
    rw [balanced,block,show 2*l-l=l by omega,←mul_pow,←norm_factor S.nb]
    simp [Q]
  have Dj : |directions x y j|=Q^2*|A.im| := by
    rw [←S.fits j,offset,bal,mul_pow,←Int.cast_pow]
    rcases block_regular (z:=S.a) (regP j ij.symm) with h|h
    · rw [h,scaled_im,abs_mul,abs_of_nonneg (sq_nonneg Q),mul_comm]
      rfl
    · rw [h,←star_pow,scaled_im,Zsqrtd.im_star,abs_mul,abs_neg,
        abs_of_nonneg (sq_nonneg Q),mul_comm]
      rfl
  rw [Dj,show |u|=|A.im| * |B.re| by simp [u,abs_mul],
    show |v|=|A.re| * |B.im| by simp [v,abs_mul]] at edge
  have NA : normZ A=P^4 := by
    dsimp only [A,Encoding.extremeP]
    rw [normZ_pow,normZ_pow,S.na,←pow_mul,←pow_mul]
    congr 1
    omega
  have NB : normZ B=Q^4 := by
    dsimp only [B,Encoding.extremeQ]
    rw [normZ_pow,normZ_pow,S.nb,←pow_mul,←pow_mul]
    congr 1
    omega
  have Aodd : Odd A.re :=
    odd_square_re (by rw [normZ_pow,S.na]; exact (StageTwo.odd_prime pOdd).pow)
  have Aprim : EFEComposite.Primitive A := by
    simpa only [A,Encoding.extremeP,←pow_mul] using primitive_gaussian_power hp pOdd S.na (2*k*2)
  have Bprim : EFEComposite.Primitive B := by
    simpa only [B,Encoding.extremeQ,←pow_mul] using primitive_gaussian_power hq qOdd S.nb (2*l*2)
  have Agt : 1<normZ A := by
    dsimp only [A,Encoding.extremeP]
    rw [normZ_pow,normZ_pow,S.na]
    have p1 : 1<(p:ℤ) := by exact_mod_cast hp.one_lt
    exact one_lt_pow₀ (one_lt_pow₀ p1 (by omega)) (by decide)
  have Ai := (EFEComposite.primitive_off_axes Aprim Agt).2
  have H : P^2<3*Q^2 := by
    simpa only [P,Q,←pow_mul,Nat.mul_comm k 2,Nat.mul_comm l 2] using first_height hp hq S
  exact balanced_impossible hq qOdd hl (by dsimp [P]; positivity) NA NB Aodd Ai Bprim H edge

#print axioms balanced_edge_excluded
end TwoPrimeCenter
