import MagicSquareResearch.EFEScaledRecovery
import MagicSquareResearch.EFEPhaseTorus

/-! The four phase curves control independently rescaled EFE rows at all depths. -/
namespace ThreePrimeResidual.EFEScaled
open FullPrime EFEFullPrime EFEExceptional EFEPhaseFibers EFEPhaseTorus

theorem powered_off_axes {p r k l : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (hk : k≠0) {a c : G} (na : normZ a=p) (nc : normZ c=r) :
    deepPhase a k * deepPhase c l ≠ 1 ∧ deepPhase a k * deepPhase c l ≠ -1 := by
  obtain ⟨P⟩ := component hp po na
  let : Fact (1 < p^2) := ⟨by have := hp.two_le; nlinarith⟩
  let z := (a^k*c^l)^2
  have zero : P.f z=0 := by
    simp only [z,map_mul,map_pow,mul_pow,←pow_mul]
    rw [Nat.mul_comm k 2,pow_mul,P.kill,zero_pow hk,zero_mul]
  have unit : IsUnit (P.f (star z)) := by
    simpa [z,star_pow,star_mul,map_pow,map_mul] using
      ((((norm_units hp hr pr nc P.f).2.pow l).mul (P.other.pow k)).pow 2)
  have nz : z≠0 := pow_ne_zero _ (mul_ne_zero
    (pow_ne_zero _ (generator_ne hp na)) (pow_ne_zero _ (generator_ne hr nc)))
  have den : emb (star z)≠0 := emb_ne (by simpa using nz)
  have rel : deepPhase a k * deepPhase c l = emb z / emb (star z) := by
    simp [deepPhase,phase,z,star_pow,star_mul,map_pow,map_mul,div_mul_div_comm,mul_pow,mul_comm]
  rw [rel]
  constructor
  · intro h
    have H : z=star z := (IsFractionRing.injective G K) (by simpa using (div_eq_iff den).mp h)
    exact unit.ne_zero ((congrArg P.f H).symm.trans zero)
  · intro h
    have H : z= -star z := (IsFractionRing.injective G K) (by simpa using (div_eq_iff den).mp h)
    exact unit.neg.ne_zero (by simpa only [map_neg] using (congrArg P.f H).symm.trans zero)

theorem points_of_scaled_center (m : Matrix) {x y : K} {e : ℕ}
    (mem : e ∈ EFEScaled.centers m x y) :
    ∃ s t v, (x,y) ∈ points (fullPattern m) s t v := by
  obtain ⟨p,q,r,k,j,l,a,b,c,hp,hq,hr,_,pr,_,po,_,_,hk,_,_,na,nb,nc,rfl,rfl,_,hL⟩ := mem
  dsimp only at hL
  simp only [scaledColumn_eq,←full_columns_eq] at hL
  rw [columns_eq] at hL
  obtain ⟨o,oriented⟩ := signed_layout hL
  have an := pow_ne_zero k (generator_ne hp na)
  have cn := pow_ne_zero l (generator_ne hr nc)
  have det := signed_to_determinant m o oriented (pow_ne_zero 4 (pow_ne_zero j (generator_ne hq nb)))
  have axis := powered_off_axes (l:=l) hp hr pr po hk.ne' na nc
  have nonzero (w : G) (hw : w≠0) : phase w≠0 :=
    div_ne_zero (emb_ne (pow_ne_zero _ hw)) (emb_ne (pow_ne_zero _ (by simpa using hw)))
  exact ⟨_,_,_,nonzero _ an,nonzero _ cn,axis.1,axis.2,equation_of_det _ an cn _ _ _ det⟩

/-- All positive depths and all distinct odd primes vary in this union. -/
theorem finite_row_scaled_roots (m : Matrix)
    (fin : ∀ s t v, (points (fullPattern m) s t v).Finite) :
    {e : ℕ | ∃ x y, e ∈ EFEScaled.centers m x y}.Finite := by
  let T := ⋃ (s : Bool), ⋃ (t : Bool), ⋃ (v : Bool), points (fullPattern m) s t v
  have finiteT : T.Finite := Set.finite_iUnion (fun s => Set.finite_iUnion (fun t =>
    Set.finite_iUnion (fin s t)))
  apply (finiteT.biUnion (t:=fun z => EFEScaled.centers m z.1 z.2)
    (fun z _ => finite_centers_at_phases m z.1 z.2)).subset
  rintro e ⟨x,y,h⟩
  obtain ⟨s,t,v,hp⟩ := points_of_scaled_center m h
  exact Set.mem_iUnion₂.mpr ⟨(x,y),Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr
    ⟨t,Set.mem_iUnion.mpr ⟨v,hp⟩⟩⟩,h⟩

#print axioms powered_off_axes
#print axioms points_of_scaled_center
#print axioms finite_row_scaled_roots
end ThreePrimeResidual.EFEScaled
