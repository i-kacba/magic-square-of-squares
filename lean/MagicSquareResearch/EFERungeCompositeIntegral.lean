import MagicSquareResearch.EFERungeIntegral
import MagicSquareResearch.EFECompositePrimitive

/-! Four-chart integrality for primitive blocks of pairwise coprime odd norm. -/
namespace ThreePrimeResidual.EFERunge
open EFEPhaseFibers

theorem primitive_conjugates_coprime {a : G} (prim : EFEComposite.Primitive a)
    (odd : Odd (normZ a)) : IsCoprime a (star a) := by
  obtain ⟨u,v,B⟩ := Int.isCoprime_iff_nat_coprime.mpr prim
  let i : G := ⟨0,1⟩
  have E : (2:G)=(u-i*v)*a+(u+i*v)*star a := by
    ext <;> simp [i,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> nlinarith [B]
  obtain ⟨k,K⟩ := odd
  have N : ((normZ a:G))=a*star a := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have C : a*star a=(2:G)*k+1 := by rw [←N,K]; push_cast; ring
  refine ⟨star a-k*(u-i*v),-k*(u+i*v),?_⟩
  linear_combination C + (k:G)*E

/-- Neither the number nor the exponents of the prime divisors of either norm
enter the four-chart argument. -/
theorem four_composite_charts {a c : G}
    (A : EFEComposite.Primitive a) (C : EFEComposite.Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c))
    (cop : (normZ a).natAbs.Coprime (normZ c).natAbs) {z : K}
    (xp : Away (star a*(normZ c:G)) z) (xm : Away (a*(normZ c:G)) z)
    (yp : Away (star c*(normZ a:G)) z) (ym : Away (c*(normZ a:G)) z) : ∃ h : G, z=emb h := by
  have H := remove_coprime_pair (primitive_conjugates_coprime A ao) xm xp
  have J := remove_coprime_pair (primitive_conjugates_coprime C co) ym yp
  have u : IsCoprime (normZ a) (normZ c) := Int.isCoprime_iff_nat_coprime.mpr cop
  have U : IsCoprime ((normZ a):G) ((normZ c):G) := u.map (Int.castRingHom G)
  obtain ⟨n,h,V⟩ := remove_coprime_pair (d:=1) U (by simpa using J) (by simpa using H)
  exact ⟨h,by simpa using V⟩

#print axioms primitive_conjugates_coprime
#print axioms four_composite_charts
end ThreePrimeResidual.EFERunge
