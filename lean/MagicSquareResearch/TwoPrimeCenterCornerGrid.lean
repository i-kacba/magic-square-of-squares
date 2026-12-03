import MagicSquareResearch.TwoPrimeCenterCorner
import MagicSquareResearch.TwoPrimeCenterShapes

/-! The modular corner exclusion applied to actual two-prime grid words. -/
namespace TwoPrimeCenter

open MagicSquareCenter ThreePrimeResidual ThreePrimeResidual.Physical FullPrime

variable {p q k l : ℕ} {x y : ℤ}

private theorem norm_neg (z : G) : normZ (-z)=normZ z := by
  simp [normZ,Zsqrtd.re_neg,Zsqrtd.im_neg]

private theorem oriented_regular (S : Encoding p q k l x y) (i : Fin 4)
    (h : Regular k (S.pIndex i)) {d : ℤ} (target : |directions x y i|=|d|) :
    ∃ C : G, normZ C=((q:ℤ)^l)^4 ∧ (S.extremeP*C).im=d := by
  let w := block S.b l (S.qIndex i)
  have wN : normZ (w^2)=((q:ℤ)^l)^4 := by
    rw [normZ_pow,block_norm S.nb l (S.ql i),←pow_mul,←pow_mul]
    congr 1
    omega
  have fit : |offset (S.word i)|=|d| := (S.fits i).trans target
  have orient : ∃ C : G, normZ C=((q:ℤ)^l)^4 ∧ |(S.extremeP*C).im|=|d| := by
    rcases block_regular (z:=S.a) h with L|R
    · refine ⟨w^2,wN,?_⟩
      rw [offset,Encoding.word,L,mul_pow] at fit
      exact fit
    · refine ⟨star (w^2),(normZ_star _).trans wN,?_⟩
      have E : S.extremeP*star (w^2)=star ((S.word i)^2) := by
        change S.extremeP*star (w^2)=star ((block S.a k (S.pIndex i)*w)^2)
        rw [R,mul_pow,star_mul]
        simp only [star_pow,star_star,Encoding.extremeP]
        exact mul_comm _ _
      simpa only [E,Zsqrtd.im_star,abs_neg,offset] using fit
  obtain ⟨C,N,H⟩ := orient
  rcases abs_eq_abs.mp H with H|H
  · exact ⟨C,N,H⟩
  · exact ⟨-C,(norm_neg C).trans N,by simp only [mul_neg,Zsqrtd.im_neg,H,neg_neg]⟩

private theorem oriented_exception (S : Encoding p q k l x y) (i : Fin 4)
    (h : ¬Regular k (S.pIndex i)) {d : ℤ} (target : |directions x y i|=|d|) :
    ∃ T : G, T.im=d ∧ (p:G)^2∣T := by
  have H := (S.fits i).trans target
  have dvdW : (p:G)∣S.word i := dvd_mul_of_dvd_left (block_exception S.na (S.pk i) h) _
  have dvdT := pow_dvd_pow_of_dvd dvdW 2
  rcases abs_eq_abs.mp H with H|H
  · exact ⟨(S.word i)^2,H,dvdT⟩
  · exact ⟨-((S.word i)^2),by simp only [Zsqrtd.im_neg,show ((S.word i)^2).im = -d from H,neg_neg],
      dvd_neg.mpr dvdT⟩

private theorem im_double (z : G) : (2*z).im=2*z.im := by
  change (((2:ℤ):G)*z).im=_
  simp [Zsqrtd.im_mul]

private theorem corner_branch (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (hk : k≠0) (S : Encoding p q k l x y) (flip : Bool)
    (exception : ¬Regular k (S.pIndex (if flip then 1 else 0))) : False := by
  let i : Fin 4 := if flip then 1 else 0
  let j : Fin 4 := if flip then 0 else 1
  let u := if flip then y else x
  let v := if flip then x else y
  let A := S.extremeP
  let P := (p:ℤ)^k
  let Q := (q:ℤ)^l
  have hp0 := StageTwo.positive_prime hp
  have hq0 := StageTwo.positive_prime hq
  have pOdd : p%2=1 := by have := S.p4; omega
  have pFloor := prime_floor hp S.p4
  have qUnit : ¬(p:ℤ) ∣ Q := by
    intro h
    change (p:ℤ) ∣ (q:ℤ)^l at h
    have d : p∣q^l := by exact_mod_cast h
    exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow d))
  have reg (z : Fin 4) (ne : z≠i) : Regular k (S.pIndex z) := by
    by_contra hz
    exact ne (S.pOne z i hz exception)
  obtain ⟨T,tI,tD⟩ := oriented_exception S i exception (d:=u)
    (by cases flip <;> simp [i,u,directions])
  obtain ⟨D,dN,dI⟩ := oriented_regular S j (reg j (by cases flip <;> decide)) (d:=v)
    (by cases flip <;> simp [j,v,directions])
  obtain ⟨E,eN,eI⟩ := oriented_regular S 2 (reg 2 (by cases flip <;> decide)) (d:=u+v)
    (by cases flip <;> simp [u,v,directions,add_comm])
  obtain ⟨F,fN,fI⟩ := oriented_regular S 3 (reg 3 (by cases flip <;> decide)) (d:=u-v)
    (by cases flip <;> simp [u,v,directions,abs_sub_comm])
  have first : (2*T-A*(E+F)).im=0 := by
    change (2*T-S.extremeP*(E+F)).im=0
    rw [mul_add,Zsqrtd.im_sub,Zsqrtd.im_add,im_double,tI,eI,fI]
    ring
  have second : (A*(2*D-(E-F))).im=0 := by
    change (S.extremeP*(2*D-(E-F))).im=0
    rw [show S.extremeP*(2*D-(E-F))=2*(S.extremeP*D)-(S.extremeP*E-S.extremeP*F) by ring]
    rw [Zsqrtd.im_sub,Zsqrtd.im_sub,im_double,dI,eI,fI]
    ring
  have distinct : |(A*E).im|≠|(A*F).im| := by
    intro H
    apply (by decide : (2:Fin 4)≠3)
    apply S.distinct
    change |(S.extremeP*E).im|=|(S.extremeP*F).im| at H
    rw [eI,fI] at H
    cases flip <;> simpa [u,v,directions,add_comm,abs_sub_comm] using H
  have normA : normZ A=P^4 := by
    dsimp only [A,Encoding.extremeP]
    rw [normZ_pow,normZ_pow,S.na,←pow_mul,←pow_mul]
    congr 1
    omega
  have primA : EFEComposite.Primitive A := by
    simpa only [A,Encoding.extremeP,←pow_mul] using primitive_gaussian_power hp pOdd S.na (2*k*2)
  have cop := Binary.cop_conj primA (normA ▸ ((StageTwo.odd_prime pOdd).pow.pow) : Odd (normZ A))
  obtain ⟨C⟩ := component hp pOdd S.na
  have Ak : C.f A=0 := by
    change C.f ((S.a^(2*k))^2)=0
    rw [map_pow,map_pow,pow_mul,C.kill,zero_pow hk,zero_pow (by decide : (2:ℕ)≠0)]
  have Au : IsUnit (C.f (star A)) := by
    simpa only [A,Encoding.extremeP,star_pow,map_pow] using (C.other.pow (2*k)).pow 2
  obtain ⟨z,Tz⟩ := tD
  have pkill : C.f ((p:G)^2)=0 := by rw [map_pow,map_natCast,←Nat.cast_pow,ZMod.natCast_self]
  have Tk : C.f T=0 := by rw [Tz,map_mul,pkill,zero_mul]
  have Tk' : C.f (star T)=0 := by
    rw [Tz,star_mul,star_pow,star_natCast,map_mul,pkill,mul_zero]
  have height : Q^2<3*P^2 := by
    have H := first_height hq hp S.swap
    simpa only [P,Q,←pow_mul,Nat.mul_comm l 2,Nat.mul_comm k 2] using H
  exact corner_excluded hp pOdd pFloor C.f (by dsimp [P]; positivity) (by dsimp [Q]; positivity)
    qUnit cop Ak Au Tk Tk' normA dN eN fN first second distinct height

theorem exception_is_edge (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (hk : k≠0)
    (S : Encoding p q k l x y) {i : Fin 4} (exception : ¬Regular k (S.pIndex i)) :
    2 ≤ i.val := by
  fin_cases i
  · exact (corner_branch hp hq pq hk S false exception).elim
  · exact (corner_branch hp hq pq hk S true exception).elim
  · decide
  · decide

#print axioms exception_is_edge
end TwoPrimeCenter
