import MagicSquareResearch.FourPrimeAllUnitElimination

/-! Primitive norms of the two three-term differences and their two
weighted sums recover the missing prime independently. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
open MagicSquareCenter FullPrime

def errors (F : Fin 4 → G) : Fin 4 → G :=
  ![F 2-F 0-F 1,F 3-F 0+F 1,F 2+F 3-2*F 0,F 2-F 3-2*F 1]

private theorem weighted_ne {U V W : G} (N : normZ U=normZ W) (M : normZ V=normZ W)
    (diff : U≠V) : U+V-2*W≠0 := by
  intro eq
  have E := congrArg Zsqrtd.re eq
  have I := congrArg Zsqrtd.im eq
  change U.re^2+U.im^2=W.re^2+W.im^2 at N
  change V.re^2+V.im^2=W.re^2+W.im^2 at M
  rw [two_mul] at E I
  simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_zero,Zsqrtd.im_zero] at E I
  have Z : (U.re-V.re)^2+(U.im-V.im)^2=0 := by
    linear_combination 2*N+2*M-(U.re+V.re+2*W.re)*E-(U.im+V.im+2*W.im)*I
  apply diff
  ext <;> nlinarith [sq_nonneg (U.re-V.re),sq_nonneg (U.im-V.im)]

theorem primitive_quotients {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (pure : ∀ j i, M j i≠1) :
    ∃ (k : Fin 4 → Fin 8) (s : Fin 4 → Bool), Function.Injective k ∧
      let F j := signedG (s j) (residual (a 0) (a 1) (a 2) (k j))
      ∀ o, errors F o≠0 ∧ primitiveNorm (errors F o)=(p 3)^4 := by
  obtain ⟨k,s,inj,h⟩ := stripped_layout S distinct pure
  let F j := signedG (s j) (residual (a 0) (a 1) (a 2) (k j))
  let P := (a 3)^4
  change ∀ j, (P*F j).im=directions x y j at h
  let K : ℤ := (p 0:ℤ)^4*(p 1:ℤ)^4*(p 2:ℤ)^4
  have N j : normZ (F j)=K := by
    have negN (z : G) : normZ (-z)=normZ z := by simp [normZ]
    cases z : s j <;> simp only [F,signedG,z,Bool.false_eq_true,if_true,if_false,negN,residual,
      normZ_mul,side_norm,normZ_pow,A.norm,K]
  have od i : Odd (p i:ℤ) := by exact_mod_cast Nat.odd_iff.mpr (A.odd i)
  have oddK : Odd K := (((od 0).pow).mul ((od 1).pow)).mul ((od 2).pow)
  have parity j : Odd ((F j).re+(F j).im) := by
    have nz := ZMod.intCast_eq_one_iff_odd.mpr (show Odd (normZ (F j)) by rw [N]; exact oddK)
    simp only [normZ,Int.cast_add,Int.cast_pow] at nz
    apply ZMod.intCast_eq_one_iff_odd.mp
    rw [Int.cast_add]
    exact (by decide : ∀ u v : ZMod 2, u^2+v^2=1 → u+v=1) _ _ nz
  have zero3 (o : Fin 4) (m : o.val<2) : errors F o≠0 := by
    obtain ⟨a0,p0⟩ := parity 0; obtain ⟨a1,p1⟩ := parity 1
    obtain ⟨a2,p2⟩ := parity 2; obtain ⟨a3,p3⟩ := parity 3
    intro E
    have V := congrArg (fun z : G => z.re+z.im) E
    fin_cases o <;> simp [errors,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub] at V m <;> omega
  have absne : |(P*F 2).im|≠|(P*F 3).im| := by
    rw [h,h]
    intro eq
    exact (by decide : (2:Fin 4)≠3) ((MagicNumbers.magnitudes_of_fits distinct S.fits).2
      ((S 2).trans (eq.trans (S 3).symm)))
  have diff : F 2≠F 3 := fun e => absne (by rw [e])
  have opp : F 2≠ -F 3 := fun e => absne (by rw [e,mul_neg,Zsqrtd.im_neg,abs_neg])
  have nonzero (o : Fin 4) : errors F o≠0 := by
    fin_cases o
    · exact zero3 _ (by decide)
    · exact zero3 _ (by decide)
    · exact weighted_ne ((N 2).trans (N 0).symm) ((N 3).trans (N 0).symm) diff
    · apply weighted_ne (V:= -F 3) ((N 2).trans (N 1).symm) _ opp
      simpa [normZ] using (N 3).trans (N 1).symm
  have real (o : Fin 4) : (P*errors F o).im=0 := by
    fin_cases o <;> simp [errors,mul_add,mul_sub,two_mul,Zsqrtd.im_add,Zsqrtd.im_sub,h,directions]
  refine ⟨k,s,inj,fun o => ⟨nonzero o,?_⟩⟩
  have z := recover_prime_power (q:=p 3) (k:=1) (b:=star (a 3)) (H.prime 3) (A.odd 3)
    ((normZ_star _).trans (A.norm 3)) (nonzero o) (by simpa [proj,star_pow,P] using real o)
  simpa using z

#print axioms primitive_quotients
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
