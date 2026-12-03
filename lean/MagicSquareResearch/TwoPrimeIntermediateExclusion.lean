import MagicSquareResearch.TwoPrimeIntermediateWords
import MagicSquareResearch.TwoPrimeIntermediateQuotient
import MagicSquareResearch.TwoPrimeIntermediateResidue
import MagicSquareResearch.ThreePrimeCenterDivisors

/-! No primitive square has a center supported on two distinct primes. -/
namespace TwoPrimeCenter.Intermediate

open ThreePrimeResidual ThreePrimeResidual.Physical FullPrime

variable {p q k l : ℕ} {x y : ℤ}

private theorem edge_pair_excluded (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (hk : k≠0) (S : Encoding p q k l x y) {i j : Fin 4} (ij : i≠j)
    (ip : ¬Regular k (S.pIndex i)) (jq : ¬Regular l (S.qIndex j))
    (iEdge : 2 ≤ i.val) (jEdge : 2 ≤ j.val) : False := by
  let A := S.extremeP
  let B := S.extremeQ
  let P := (p:ℤ)^k
  let Q := (q:ℤ)^l
  have pp := StageTwo.positive_prime hp
  have qq := StageTwo.positive_prime hq
  have posP : 0<P := by dsimp [P]; positivity
  have posQ : 0<Q := by dsimp [Q]; positivity
  have pOdd : p%2=1 := by have := S.p4; omega
  have qOdd : q%2=1 := by have := S.q4; omega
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
  have Aprim : EFEComposite.Primitive A := by
    simpa only [A,Encoding.extremeP,←pow_mul] using primitive_gaussian_power hp pOdd S.na (2*k*2)
  have Bprim : EFEComposite.Primitive B := by
    simpa only [B,Encoding.extremeQ,←pow_mul] using primitive_gaussian_power hq qOdd S.nb (2*l*2)
  obtain ⟨ε,Cp,Cq,e2,np,nq,dv,rq,rp⟩ := coupled_words S ij ip jq iEdge jEdge
  obtain ⟨δ,eqQ,bq⟩ := edge_quotient posP posQ Aprim NA (nq.trans NB) NB
    ((signed_star_norm e2 B).trans NB) rq
  obtain ⟨ν,eqP,bp⟩ := edge_quotient posQ posP Bprim NB (np.trans NA) NA
    ((signed_star_norm e2 A).trans NA) rp
  have bound := edge_product_bound posP posQ bq bp
  obtain ⟨C⟩ := component hp pOdd S.na
  have Ak : C.f A=0 := by
    change C.f ((S.a^(2*k))^2)=0
    rw [map_pow,map_pow,pow_mul,C.kill,zero_pow hk,zero_pow (by decide : (2:ℕ)≠0)]
  have Au : IsUnit (C.f (star A)) := by
    simpa only [A,Encoding.extremeP,star_pow,map_pow] using (C.other.pow (2*k)).pow 2
  obtain ⟨bU,bU'⟩ := norm_units hp hq pq S.nb C.f
  have Bu : IsUnit (C.f B) := by
    simpa only [B,Encoding.extremeQ,map_pow] using (bU.pow (2*l)).pow 2
  have Bu' : IsUnit (C.f (star B)) := by
    simpa only [B,Encoding.extremeQ,star_pow,map_pow] using (bU'.pow (2*l)).pow 2
  have pkill : C.f ((p:G)^2)=0 := by rw [map_pow,map_natCast,←Nat.cast_pow,ZMod.natCast_self]
  have zero {w : G} (D : (p:G)^2∣w) : C.f w=0 := by
    obtain ⟨z,H⟩ := D
    rw [H,map_mul,pkill,zero_mul]
  exact coupled_residue (prime_floor hp S.p4) C.f e2 Ak Au Bu Bu' (zero dv)
    (zero (star_rational_dvd dv)) eqQ eqP nq bound

theorem encoding_excluded (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (hk : k≠0) (hl : l≠0) (S : Encoding p q k l x y) : False := by
  obtain ⟨i,j,ne,ip,jq⟩ := exceptions S
  have iEdge := exception_is_edge hp hq pq hk S ip
  have jEdge := exception_is_edge hq hp pq.symm hl S.swap jq
  exact edge_pair_excluded hp hq pq hk S ne ip jq iEdge jEdge

end TwoPrimeCenter.Intermediate

namespace MagicSquareCenter

/-- All positive exponents and both orders of the prime powers. -/
theorem primitive_center_ne_two_prime {p q k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (hk : 0<k) (hl : 0<l) :
    ¬ PrimitiveCenter (p^k*q^l) := by
  rintro ⟨x,y,_,hi,hs,pr⟩
  obtain ⟨S⟩ := TwoPrimeCenter.encode_grid hp hq pq hk.ne' hl.ne' hi hs pr
  exact TwoPrimeCenter.Intermediate.encoding_excluded hp hq pq hk.ne' hl.ne' S

#print axioms TwoPrimeCenter.Intermediate.encoding_excluded
#print axioms primitive_center_ne_two_prime
end MagicSquareCenter
