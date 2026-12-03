import MagicSquareResearch.ThreePrimeBinaryComparison
import MagicSquareResearch.ThreePrimeContentCensus

/-! A level-two coupled comparison from a signed layout. -/
namespace ThreePrimeResidual.StageFive

open Physical Physical.Binary FullPrime StageTwo AuditStageOne

def coefficient (o : Fin 4) (i : Fin 3) : ℤ :=
  if o.val < 2 ∧ i=0 then 2 else 1

private def target (x y : ℤ) (o : Fin 4) : Fin 3 → ℤ :=
  if o=0 then ![y,-(x+y),x-y]
  else if o=1 then ![x,-(x+y),-(x-y)]
  else if o=2 then ![x,-y,-(x-y)]
  else ![x,y,-(x+y)]

private theorem target_abs (x y : ℤ) (o : Fin 4) (i : Fin 3) :
    |target x y o i|=|MagicSquareCenter.directions x y (retained o i)| := by
  fin_cases o <;> fin_cases i <;> simp [target,retained,MagicSquareCenter.directions] <;>
    simp only [abs_eq_max_neg] <;> omega

private theorem target_zero (x y : ℤ) (o : Fin 4) :
    ∑ i : Fin 3, coefficient o i * target x y o i = 0 := by
  fin_cases o <;> simp [Fin.sum_univ_three,target,coefficient] <;> ring

def oriented (W : Fin 4 → G) (o : Fin 4) (flip : Fin 3 → Bool) (i : Fin 3) :=
  ContentCensus.conjugate (flip i) (W (retained o i))

private theorem oriented_abs (W : Fin 4 → G) (o : Fin 4) (flip : Fin 3 → Bool) (i : Fin 3) :
    |offset (oriented W o flip i)|=|offset (W (retained o i))| := by
  cases h : flip i
  · simp [oriented,ContentCensus.conjugate,h]
  · simp [oriented,ContentCensus.conjugate,h,offset,←star_pow,Zsqrtd.im_star]

private theorem oriented_relation {W : Fin 4 → G}
    (L : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (o : Fin 4) (flip : Fin 3 → Bool) :
    ∃ signs : Fin 3 → Bool, ∑ i, (signI (signs i)*coefficient o i)*offset (oriented W o flip i)=0 := by
  obtain ⟨x,y,h0,h1,h2,h3⟩ := L
  have eq (j : Fin 4) : |offset (W j)|=|MagicSquareCenter.directions x y j| := by
    fin_cases j
    · exact (abs_eq_abs.mpr h0).symm
    · exact (abs_eq_abs.mpr h1).symm
    · exact abs_eq_abs.mpr h2
    · exact abs_eq_abs.mpr h3
  have sign (i : Fin 3) : ∃ t : Bool,
      signI t * offset (oriented W o flip i)=target x y o i := by
    have H := (oriented_abs W o flip i).trans ((eq (retained o i)).trans (target_abs x y o i).symm)
    rcases abs_eq_abs.mp H with h|h
    · exact ⟨false,by simpa [signI] using h⟩
    · exact ⟨true,by simp [signI,h]⟩
  choose s hs using sign
  refine ⟨s,?_⟩
  calc
    _ = ∑ i, coefficient o i * (signI (s i)*offset (oriented W o flip i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp only [hs]; exact target_zero x y o

private theorem sum_order {R : Type*} [AddCommMonoid R] (T : Fin 3 → R)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∑ l, T l = T k + T i + T j := by
  have E : (Finset.univ : Finset (Fin 3)) = {k, i, j} := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide
  have K : k ∉ ({i, j} : Finset (Fin 3)) := by simp [Ne.symm ik, Ne.symm jk]
  rw [E, Finset.sum_insert K, Finset.sum_pair ij, add_assoc]

/-- Rationality of the oriented squared-word sum gives the other side of
the divisor. The exceptional term vanishes after reduction at that side. -/
theorem divide_pair {W : Fin 4 → G} {F β z : G}
    (L : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (o : Fin 4) (flip : Fin 3 → Bool) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hi : (oriented W o flip i)^2=F*z) (hj : (oriented W o flip j)^2=F*star z)
    (hx : β*star β∣oriented W o flip k)
    (dv : β^2∣F) (cop : IsCoprime ((star β)^2) F) (skew : Bool)
    (ci : coefficient o i = (if skew then 2 else 1)) (cj : coefficient o j = 1) :
    ∃ a b : Bool, (star β)^2∣((signI a*(if skew then 2 else 1):ℤ):G)*z+(signI b:G)*star z := by
  obtain ⟨bits,rel⟩ := oriented_relation L o flip
  let s := fun l => signI (bits l) * coefficient o l
  let V := oriented W o flip
  let H := ∑ l, (s l:G)*(V l)^2
  have real : H.im=0 := by
    simpa only [H,s,V,offset,Fin.sum_univ_three,Zsqrtd.im_add,Zsqrtd.im_mul,Zsqrtd.re_intCast,
      Zsqrtd.im_intCast,zero_mul,add_zero,zero_add] using rel
  have self : star H=H := by ext <;> simp [Zsqrtd.re_star,Zsqrtd.im_star,real]
  let X := (s k:G)*(V k)^2
  let Y := (s i:G)*z + (s j:G)*star z
  have eq : H=X+F*Y := by
    dsimp only [H]
    rw [sum_order _ ij ik jk]
    change X+(s i:G)*(oriented W o flip i)^2+(s j:G)*(oriented W o flip j)^2 = X+F*Y
    rw [hi,hj]
    dsimp [Y]
    ring
  have from_exc (d : G) (hd : d ∣ V k) : d^2∣X := by
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
  have B : β^2∣H := by
    rw [eq]
    exact dvd_add (from_exc β ((dvd_mul_right β (star β)).trans hx)) (dvd_mul_of_dvd_left dv _)
  have D : (star β)^2∣H := by
    obtain ⟨u,hu⟩ := B
    refine ⟨star u,?_⟩
    calc
      H = star H := self.symm
      _ = (star β)^2*star u := by rw [hu,star_mul,star_pow,mul_comm]
  have E := dvd_sub D (from_exc (star β) ((dvd_mul_left (star β) β).trans hx))
  rw [show H-X=F*Y by rw [eq]; ring] at E
  have Yd := cop.dvd_of_dvd_mul_left E
  refine ⟨bits i,bits j,?_⟩
  simpa [Y,s,ci,cj] using Yd

private theorem prime_norms_coprime {a b : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (na : normZ a=p) (nb : normZ b=q) : IsCoprime a b := by
  apply cop_gauss
  rw [na,nb]
  simpa only [Int.natAbs_natCast] using (Nat.coprime_primes hp hq).mpr pq

def common (A β C : G) (u v w : ℕ) (s : Bool) :=
  A^u*β^(v+2)*(StageTwo.side C s)^w

/-- The two unequal terms at level two leave the square of a prime
generator and its conjugate, with their actual layout multiplicities. -/
theorem coupled_level_two {W : Fin 4 → G} {a b c : ℕ} {A β C : G}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ba : b≠a) (bc : b≠c)
    (bo : b%2=1) (co : c%2=1) (na : normZ A=a) (nb : normZ β=b) (nc : normZ C=c)
    (L : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (o : Fin 4) (flip : Fin 3 → Bool) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (u v w : ℕ) (sideC skew : Bool)
    (hi : (oriented W o flip i)^2=common A β C u v w sideC*C^2)
    (hj : (oriented W o flip j)^2=common A β C u v w sideC*star (C^2))
    (hx : β*star β∣oriented W o flip k)
    (ci : coefficient o i = (if skew then 2 else 1)) (cj : coefficient o j = 1) :
    (if skew then (b:ℤ) else (b:ℤ)^2) < c := by
  let F := common A β C u v w sideC
  have nβ : normZ (star β)=b := (normZ_star _).trans nb
  have nC : normZ (StageTwo.side C sideC)=c := (StageTwo.side_norm _ _).trans nc
  have bp : EFEComposite.Primitive β := by simpa using primitive_gaussian_power hb bo nb 1
  have barA := prime_norms_coprime hb ha ba nβ na
  have barB := (cop_conj bp (nb ▸ odd_prime bo)).symm
  have barC := prime_norms_coprime hb hc bc nβ nC
  have pF : IsCoprime ((star β)^2) F :=
    (((barA.pow_right (n:=u)).mul_right (barB.pow_right (n:=v+2))).mul_right
      (barC.pow_right (n:=w))).pow_left
  have dvdF : β^2∣F := by
    refine ⟨A^u*β^v*(StageTwo.side C sideC)^w,?_⟩
    simp only [F,common,pow_add]
    ring
  obtain ⟨x,y,h⟩ := divide_pair L o flip i j k ij ik jk hi hj hx dvdF pF skew ci cj
  obtain ⟨P⟩ := component hc co nc
  have axes : (C^2).re≠0 ∧ (C^2).im≠0 := by
    simpa using (axes_of_factor hc P 1 (by decide) (w:=1) (by simp))
  have gN : normZ ((star β)^2)=(b:ℤ)^2 := by rw [normZ_pow,nβ]
  have zN : normZ (C^2)=(c:ℤ)^2 := by rw [normZ_pow,nc]
  have B := positive_prime hb
  have C' := positive_prime hc
  have ob := odd_prime bo
  have oc := odd_prime co
  cases skew
  · apply axis_comparison B C' ob (primitive_gaussian_power hb bo nβ 2) gN zN axes.1 axes.2
    cases x <;> cases y <;> simp only [signI] at h <;> norm_num at h
    · exact Or.inl (by simpa only [star_pow] using h)
    · exact Or.inr (by simpa [sub_eq_add_neg] using h)
    · exact Or.inr (by simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr h)
    · exact Or.inl (by simpa [add_comm] using dvd_neg.mpr h)
  · apply skew_comparison B C' ob oc gN zN axes.1 axes.2
    cases x <;> cases y <;> simp only [signI] at h <;> norm_num at h
    · exact Or.inl (by simpa only [star_pow] using h)
    · exact Or.inr (by simpa [sub_eq_add_neg] using h)
    · exact Or.inr (by simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr h)
    · exact Or.inl (by simpa [add_comm] using dvd_neg.mpr h)

#print axioms divide_pair
#print axioms coupled_level_two

end ThreePrimeResidual.StageFive

