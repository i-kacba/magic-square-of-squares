import MagicSquareResearch.TwoDirectionCompositeBlock
import MagicSquareResearch.TwoPrimeIntermediateQuotient
import MagicSquareResearch.TwoPrimeIntermediateResidue

/-! The two edge equations and the residue obstruction for composite blocks. -/
namespace TwoDirectionComposite

open MagicSquareCenter ThreePrimeResidual TwoPrimeCenter.Intermediate

private theorem extreme_shape (P Q : Block) {z : ℤ} {j : Fin 4}
    (p : j≠P.omitted) (q : j≠Q.omitted) (fit : |offset (P.word j*Q.word j)|=|z|) :
    |z|=|(P.extremeSquare*Q.extremeSquare).im| ∨
    |z|=|(P.extremeSquare*star Q.extremeSquare).im| := by
  rw [←fit]
  rcases P.extreme j p with L|L <;> rcases Q.extreme j q with R|R
  · left
    simp only [offset,L,R,mul_pow,Block.extremeSquare]
  · right
    simp only [offset,L,R,mul_pow,star_pow,Block.extremeSquare]
  · right
    have H : star P.extremeSquare*Q.extremeSquare=star (P.extremeSquare*star Q.extremeSquare) := by
      simp only [star_mul,star_star,mul_comm]
    rw [offset,L,R,mul_pow,←star_pow]
    change |(star P.extremeSquare*Q.extremeSquare).im|=_
    rw [H,Zsqrtd.im_star,abs_neg]
  · left
    rw [offset,L,R,mul_pow,←star_pow,←star_pow,←star_mul,Zsqrtd.im_star,abs_neg,mul_comm]
    rfl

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

/-- The projections of the actual four words force one common relative
sign in both real edge relations. -/
theorem coupled_words (P Q : Block) (ne : P.omitted≠Q.omitted)
    {x y : ℤ} (fit : ∀ j, |offset (P.word j*Q.word j)|=|directions x y j|)
    (distinct : Function.Injective (fun j => |directions x y j|))
    (pEdge : 2 ≤ P.omitted.val) (qEdge : 2 ≤ Q.omitted.val) :
    let A := P.extremeSquare
    let B := Q.extremeSquare
    ∃ (ε : ℤ) (Cp Cq : G), ε^2=1 ∧ normZ Cp=P.size^4 ∧ normZ Cq=Q.size^4 ∧
      (∀ p : ℕ, p.Prime → p∣(normZ P.generator).natAbs → (p:G)^2∣Cp) ∧
      (A*(Cq-B-(ε:G)*star B)).im=0 ∧ (B*(Cp-A-(ε:G)*star A)).im=0 := by
  let A := P.extremeSquare
  let B := Q.extremeSquare
  let X := (A*B).im
  let Y := (A*star B).im
  have shape (t : Fin 4) (corner : t.val<2) : |directions x y t|=|X| ∨ |directions x y t|=|Y| :=
    extreme_shape P Q (by intro h; have H := congrArg Fin.val h; omega)
      (by intro h; have H := congrArg Fin.val h; omega) (fit t)
  have corners : (|x|=|X| ∧ |y|=|Y|) ∨ (|y|=|X| ∧ |x|=|Y|) := by
    have H := shape 0 (by decide)
    have K := shape 1 (by decide)
    have D : |x|≠|y| := fun h => (by decide : (0:Fin 4)≠1) (distinct h)
    change |x|=|X| ∨ |x|=|Y| at H
    change |y|=|X| ∨ |y|=|Y| at K
    rcases H with h|h <;> rcases K with k'|k'
    · exact (D (h.trans k'.symm)).elim
    · exact Or.inl ⟨h,k'⟩
    · exact Or.inr ⟨k',h⟩
    · exact (D (h.trans k'.symm)).elim
  obtain ⟨ε,εsq,J,I⟩ := edge_order ne pEdge qEdge corners
  obtain ⟨Cq,nq,qI,_⟩ := align P Q Q.omitted ne.symm ((fit _).trans J)
  obtain ⟨Cp,np,pI,pD⟩ := align Q P P.omitted ne
    ((by simpa only [mul_comm] using fit P.omitted : _ = |directions x y P.omitted|).trans I)
  have Y' : (B*star A).im= -Y := by
    rw [show B*star A=star (A*star B) by simp only [star_mul,star_star],Zsqrtd.im_star]
  change (A*Cq).im=X+ε*Y at qI
  change (B*Cp).im=X-ε*Y at pI
  refine ⟨ε,Cp,Cq,εsq,np,nq,fun p hp pd => pD (P.exceptional_dvd p hp pd),?_,?_⟩
  · change (A*(Cq-B-(ε:G)*star B)).im=0
    rw [mul_sub,mul_sub,mul_left_comm A (ε:G),Zsqrtd.im_sub,Zsqrtd.im_sub,im_scale,qI]
    change X+ε*Y-X-ε*Y=0
    ring
  · change (B*(Cp-A-(ε:G)*star A)).im=0
    rw [mul_sub,mul_sub,mul_left_comm B (ε:G),Zsqrtd.im_sub,Zsqrtd.im_sub,im_scale,pI,Y']
    rw [mul_comm B A]
    change X-ε*Y-X-ε*(-Y)=0
    ring

theorem edges_excluded (P Q : Block)
    (cop : (normZ P.generator).natAbs.Coprime (normZ Q.generator).natAbs)
    (ne : P.omitted≠Q.omitted) {x y : ℤ}
    (fit : ∀ j, |offset (P.word j*Q.word j)|=|directions x y j|)
    (distinct : Function.Injective (fun j => |directions x y j|))
    (pEdge : 2 ≤ P.omitted.val) (qEdge : 2 ≤ Q.omitted.val) : False := by
  obtain ⟨ε,Cp,Cq,e2,np,nq,D,rq,rp⟩ := coupled_words P Q ne fit distinct pEdge qEdge
  obtain ⟨δ,eqQ,bq⟩ := edge_quotient P.size_pos Q.size_pos P.extreme_primitive P.extreme_norm
    nq Q.extreme_norm ((signed_star_norm e2 Q.extremeSquare).trans Q.extreme_norm) rq
  obtain ⟨ν,eqP,bp⟩ := edge_quotient Q.size_pos P.size_pos Q.extreme_primitive Q.extreme_norm
    np P.extreme_norm ((signed_star_norm e2 P.extremeSquare).trans P.extreme_norm) rp
  have bound := edge_product_bound P.size_pos Q.size_pos bq bp
  obtain ⟨p,hp,p4,pd,f,Ak,Au⟩ := P.extreme_component
  have copB : p.Coprime (normZ Q.extremeSquare).natAbs := by
    rw [Q.extreme_norm,Int.natAbs_pow]
    exact (Nat.Coprime.coprime_dvd_left pd cop).pow_right 4
  have Bu := EFERunge.units_at_coprime_norm f copB
  have dv := D p hp pd
  exact coupled_residue (TwoPrimeCenter.prime_floor hp p4) f e2 Ak Au Bu.1 Bu.2
    (rational_square_zero f dv) (rational_square_zero f (star_rational_dvd dv))
    eqQ eqP (nq.trans Q.extreme_norm.symm) bound

#print axioms coupled_words
#print axioms edges_excluded
end TwoDirectionComposite
