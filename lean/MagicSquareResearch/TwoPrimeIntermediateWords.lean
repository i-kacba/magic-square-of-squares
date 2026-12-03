import MagicSquareResearch.TwoPrimeCenterCornerGrid

/-! The shared sign in the two physical edge relations. -/
namespace TwoPrimeCenter.Intermediate

open MagicSquareCenter ThreePrimeResidual

theorem star_rational_dvd {p : ℕ} {Z : G} (h : (p:G)^2∣Z) : (p:G)^2∣star Z := by
  obtain ⟨w,hw⟩ := h
  exact ⟨star w,by rw [hw,star_mul,star_pow,star_natCast,mul_comm]⟩

private theorem norm_neg (z : G) : normZ (-z)=normZ z := by
  simp [normZ,Zsqrtd.re_neg,Zsqrtd.im_neg]

private theorem align {p q k l : ℕ} {x y : ℤ} (S : Encoding p q k l x y) (i : Fin 4)
    (regular : Regular k (S.pIndex i)) {d : ℤ} (target : |directions x y i|=|d|) :
    ∃ C : G, normZ C=normZ S.extremeQ ∧ (S.extremeP*C).im=d ∧
      ∀ {s : ℕ}, (s:G)∣block S.b l (S.qIndex i) → (s:G)^2∣C := by
  let w := block S.b l (S.qIndex i)
  have wN : normZ (w^2)=normZ S.extremeQ := by
    rw [normZ_pow,block_norm S.nb l (S.ql i),Encoding.extremeQ,normZ_pow,normZ_pow,S.nb]
  have fit : |offset (S.word i)|=|d| := (S.fits i).trans target
  have orient : ∃ C : G, normZ C=normZ S.extremeQ ∧ |(S.extremeP*C).im|=|d| ∧
      ∀ {s : ℕ}, (s:G)∣w → (s:G)^2∣C := by
    rcases block_regular (z:=S.a) regular with L|R
    · refine ⟨w^2,wN,?_,fun D => pow_dvd_pow_of_dvd D 2⟩
      rw [offset,Encoding.word,L,mul_pow] at fit
      exact fit
    · refine ⟨star (w^2),(normZ_star _).trans wN,?_,fun D => star_rational_dvd (pow_dvd_pow_of_dvd D 2)⟩
      have E : S.extremeP*star (w^2)=star ((S.word i)^2) := by
        change S.extremeP*star (w^2)=star ((block S.a k (S.pIndex i)*w)^2)
        rw [R,mul_pow,star_mul]
        simp only [star_pow,star_star,Encoding.extremeP]
        exact mul_comm _ _
      simpa only [E,Zsqrtd.im_star,abs_neg,offset] using fit
  obtain ⟨C,N,H,D⟩ := orient
  rcases abs_eq_abs.mp H with H|H
  · exact ⟨C,N,H,D⟩
  · exact ⟨-C,(norm_neg C).trans N,by simp only [mul_neg,Zsqrtd.im_neg,H,neg_neg],
      fun h => dvd_neg.mpr (D h)⟩

private theorem unordered_edges {x y X Y : ℤ}
    (corners : (|x|=|X| ∧ |y|=|Y|) ∨ (|y|=|X| ∧ |x|=|Y|)) :
    (|x+y|=|X+Y| ∧ |x-y|=|X-Y|) ∨ (|x-y|=|X+Y| ∧ |x+y|=|X-Y|) := by
  rcases corners with ⟨X0,Y0⟩|⟨Y0,X0⟩ <;>
    rcases abs_eq_abs.mp X0 with H|H <;> rcases abs_eq_abs.mp Y0 with K|K <;>
    first
    | exact Or.inl ⟨abs_eq_abs.mpr (by omega),abs_eq_abs.mpr (by omega)⟩
    | exact Or.inr ⟨abs_eq_abs.mpr (by omega),abs_eq_abs.mpr (by omega)⟩

private theorem edge_order {x y X Y : ℤ} {i j : Fin 4} (ne : i≠j)
    (iEdge : 2 ≤ i.val) (jEdge : 2 ≤ j.val)
    (corners : (|x|=|X| ∧ |y|=|Y|) ∨ (|y|=|X| ∧ |x|=|Y|)) :
    ∃ ε : ℤ, ε^2=1 ∧ |directions x y j|=|X+ε*Y| ∧ |directions x y i|=|X-ε*Y| := by
  have eq : (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases unordered_edges corners with ⟨U,V⟩|⟨U,V⟩
  · exact ⟨-1,by decide,by simpa [directions,sub_eq_add_neg] using V,
      by simpa [directions] using U⟩
  · exact ⟨1,by decide,by simpa [directions] using U,by simpa [directions] using V⟩
  · exact ⟨1,by decide,by simpa [directions] using U,by simpa [directions] using V⟩
  · exact ⟨-1,by decide,by simpa [directions,sub_eq_add_neg] using V,
      by simpa [directions] using U⟩

private theorem im_scale (z : G) (s : ℤ) : ((s:G)*z).im=s*z.im := by
  simp [Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast]

/-- Orient the two edges by the same selected sign of the second corner.
The coefficient of the conjugate corner term is then identical for both
quotients. -/
theorem coupled_words {p q k l : ℕ} {x y : ℤ} (S : Encoding p q k l x y)
    {i j : Fin 4} (ne : i≠j)
    (ip : ¬Regular k (S.pIndex i)) (jq : ¬Regular l (S.qIndex j))
    (iEdge : 2 ≤ i.val) (jEdge : 2 ≤ j.val) :
    let A := S.extremeP
    let B := S.extremeQ
    ∃ (ε : ℤ) (Cp Cq : G), ε^2=1 ∧ normZ Cp=normZ A ∧ normZ Cq=normZ B ∧
      (p:G)^2∣Cp ∧
      (A*(Cq-B-(ε:G)*star B)).im=0 ∧ (B*(Cp-A-(ε:G)*star A)).im=0 := by
  let A := S.extremeP
  let B := S.extremeQ
  let X := (A*B).im
  let Y := (A*star B).im
  have regP (t : Fin 4) (nt : t≠i) : Regular k (S.pIndex t) := by
    by_contra ht
    exact nt (S.pOne _ _ ht ip)
  have regQ (t : Fin 4) (nt : t≠j) : Regular l (S.qIndex t) := by
    by_contra ht
    exact nt (S.qOne _ _ ht jq)
  have shape (t : Fin 4) (corner : t.val<2) : |directions x y t|=|X| ∨ |directions x y t|=|Y| :=
    extreme_shape S t (regP t (by intro h; have H := congrArg Fin.val h; omega))
      (regQ t (by intro h; have H := congrArg Fin.val h; omega))
  have corners : (|x|=|X| ∧ |y|=|Y|) ∨ (|y|=|X| ∧ |x|=|Y|) := by
    have H := shape 0 (by decide)
    have K := shape 1 (by decide)
    have D : |x|≠|y| := fun h => (by decide : (0:Fin 4)≠1) (S.distinct h)
    change |x|=|X| ∨ |x|=|Y| at H
    change |y|=|X| ∨ |y|=|Y| at K
    rcases H with h|h <;> rcases K with k'|k'
    · exact (D (h.trans k'.symm)).elim
    · exact Or.inl ⟨h,k'⟩
    · exact Or.inr ⟨k',h⟩
    · exact (D (h.trans k'.symm)).elim
  obtain ⟨ε,εsq,J,I⟩ := edge_order ne iEdge jEdge corners
  obtain ⟨Cq,nq,qI,_⟩ := align S j (regP j ne.symm) J
  obtain ⟨Cp,np,pI,pD⟩ := align S.swap i (regQ i ne) I
  have PD := pD (block_exception S.na (S.pk i) ip)
  have Y' : (B*star A).im= -Y := by
    rw [show B*star A=star (A*star B) by simp only [star_mul,star_star],Zsqrtd.im_star]
  change (A*Cq).im=X+ε*Y at qI
  change (B*Cp).im=X-ε*Y at pI
  refine ⟨ε,Cp,Cq,εsq,np,nq,PD,?_,?_⟩
  · change (A*(Cq-B-(ε:G)*star B)).im=0
    rw [mul_sub,mul_sub,mul_left_comm A (ε:G),Zsqrtd.im_sub,Zsqrtd.im_sub,im_scale,qI]
    change X+ε*Y-X-ε*Y=0
    ring
  · change (B*(Cp-A-(ε:G)*star A)).im=0
    rw [mul_sub,mul_sub,mul_left_comm B (ε:G),Zsqrtd.im_sub,Zsqrtd.im_sub,im_scale,pI,Y']
    rw [mul_comm B A]
    change X-ε*Y-X-ε*(-Y)=0
    ring

#print axioms coupled_words
end TwoPrimeCenter.Intermediate
