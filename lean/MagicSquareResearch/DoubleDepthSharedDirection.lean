import MagicSquareResearch.DoubleDepthTripleLight
import MagicSquareResearch.DoubleDepthMultiplicity
import MagicSquareResearch.ThreePrimeSharedEdgeBalanced

/-! A shared partial direction cannot coexist with a balanced simple prime
in a different direction. This removes all signed 1112 relations through
five split prime factors, counted with multiplicity. -/
namespace MagicSquareCenter.DoubleDepthCorners

open ThreePrimeResidual PhaseRelations OffsetProductOverlap GlobalQuartet AllDepthTripleLight
open ThreePrimeResidual.Physical.Binary.ThreeBlock
open ThreePrimeResidual.DoubleInterior (depths)

/-- All three remaining denominators must be full if the two repeated primes
both have exponent two in the same denominator. -/
theorem shared_direction_isolated {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e p q r : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (j : Fin 4) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    cornerLCM D=(p^2*q^2*r)^2 → (D j).factorization p=2 → (D j).factorization q=2 →
    2≤j.val ∧ SharedEdge.PrimeConditions p q ∧ ∀ t, t≠j → D t=cornerLCM D := by
  intro D lcm vp vq
  obtain ⟨edge,_,_,test⟩ := shared_denominator_all_scales lines center distinct sq hp hq hr pq pr qr j lcm vp vq
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨w,W,F⟩ := SquareSignedSubsets.exact_grid_words (board ▸ sq)
  obtain ⟨d,u,v,z,dp,prim,inj,square,_,_,_,E,L,_⟩ :=
    primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w W (fun t => congrArg abs (F t))
  change D=offsetDens d u v at E
  change cornerLCM D=d^2 at L
  have root : d=p^2*q^2*r := Nat.pow_left_injective (by decide : 2≠0) (L.symm.trans lcm)
  have H := double_depth_powers root hp hq hr pq pr qr
  obtain ⟨a,I,N,B,rep⟩ := physical_indices H prim square
  have trunc := truncated_valuation H prim inj square N B rep
  have depth := three_prime_depths root hp hq hr
  have P : d.factorization p=2 := by simp [depth,pq,pr]
  have Q : d.factorization q=2 := by simp [depth,pq.symm,qr]
  have R : d.factorization r=1 := by simp [depth,pr.symm,qr.symm]
  have atP := denominator_exponent dp inj p j
  have atQ := denominator_exponent dp inj q j
  rw [←E,vp,P] at atP
  rw [←E,vq,Q] at atQ
  have tp := trunc 0 j
  have tq := trunc 1 j
  change min 4 ((directions u v j).natAbs.factorization p)=2*min (I j 0) (4-I j 0) at tp
  change min 4 ((directions u v j).natAbs.factorization q)=2*min (I j 1) (4-I j 1) at tq
  have iP : I j 0=1 ∨ I j 0=3 := by omega
  have iQ : I j 1=1 ∨ I j 1=3 := by omega
  have outside (b : ℕ) (hb : b.Prime) (bd : b∣d) (vpos : 0<(directions u v j).natAbs.factorization b) :
      ∀ t, t≠j → (directions u v t).natAbs.factorization b=0 := by
    obtain ⟨l,_,rest⟩ := content_direction dp hb bd prim inj square
    have eq : j=l := by
      by_contra ne
      rw [rest j ne] at vpos
      omega
    subst l
    exact rest
  have punit := outside p hp (H.dvd_center 0) (by omega)
  have qunit := outside q hq (H.dvd_center 1) (by omega)
  have rden (t : Fin 4) (ne : t≠j) : (offsetDens d u v t).factorization r=2 := by
    have no : I t 2≠1 := fun bal =>
      SharedEdge.Balanced.grid_excluded H prim inj square N B rep edge ne iP iQ bal
    have bound : I t 2≤2 := B t 2
    have tr := trunc 2 t
    change min 2 ((directions u v t).natAbs.factorization r)=2*min (I t 2) (2-I t 2) at tr
    rw [denominator_exponent dp inj,R]
    omega
  refine ⟨edge,test (fun t ne => by change (D t).factorization r=2; rw [E]; exact rden t ne),?_⟩
  intro t ne
  have vp4 : (offsetDens d u v t).factorization p=4 := by rw [denominator_exponent dp inj,P,punit t ne]
  have vq4 : (offsetDens d u v t).factorization q=4 := by rw [denominator_exponent dp inj,Q,qunit t ne]
  rw [lcm,E,denominator_from_three_exponents dp root hp hq hr pq pr qr t vp4 vq4 (rden t ne)]
  ring

/-- No signing, heavy position, or choice of physical Gaussian representatives
can realize this relation when the corner lcm determines a p²q²r root. -/
theorem no_triple_light_at_double_depth {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e p q r : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (lcm : cornerLCM (offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1))=(p^2*q^2*r)^2) :
    (fun j => (coefficient heavy sg j : ℚ)) ∉ torsionRelations w := by
  intro normal
  let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
  obtain ⟨_,_,_,_,dh,light,ne,dl,_,_⟩ := signed_triple_light_denominators lines center distinct sq
    hp hq hr pq pr qr w wn fit heavy sg normal lcm
  change D heavy=(p*q*r)^2 at dh
  change D light=(p*q)^4 at dl
  have val (t : ℕ) : (D heavy).factorization t =
      2*((if t=p then 1 else 0)+(if t=q then 1 else 0)+(if t=r then 1 else 0)) := by
    rw [dh,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact congrArg (2*·) (three_prime_depths (show p*q*r=p^1*q^1*r by simp) hp hq hr t)
  have P : (D heavy).factorization p=2 := by simp [val,pq,pr]
  have Q : (D heavy).factorization q=2 := by simp [val,pq.symm,qr]
  have full := (shared_direction_isolated lines center distinct sq hp hq hr pq pr qr heavy lcm P Q).2.2 light ne
  change D light=cornerLCM D at full
  have eq := dl.symm.trans (full.trans lcm)
  have rdvd : r∣(p*q)^4 := by
    rw [eq]
    exact (dvd_mul_left r (p^2*q^2)).trans (dvd_pow_self _ (by decide : 2≠0))
  rcases hr.dvd_mul.mp (hr.dvd_of_dvd_pow rdvd) with h|h
  · exact pr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
  · exact qr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm

/-- With this signed phase relation, the actual center root has at least six
prime factors congruent to one modulo four, counted with multiplicity. -/
theorem triple_light_requires_six_split_factors {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (normal : (fun j => (coefficient heavy sg j : ℚ)) ∈ torsionRelations w) :
    6≤(splitPrimeFactors e).length := by
  by_contra! h
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr,lcm⟩ := five_factor_lcm_of_relation lines center distinct sq w wn fit
    heavy sg normal (by omega)
  exact no_triple_light_at_double_depth lines center distinct sq hp hq hr pq pr qr w wn fit heavy sg lcm normal

/-- The lower bound survives removing an arbitrary common square scale. The
square root of the corner lcm is the primitive center root on the same board. -/
theorem six_factors_in_primitive_root {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (normal : (fun j => (coefficient heavy sg j : ℚ)) ∈ torsionRelations w) :
    6≤(splitPrimeFactors (cornerLCM (offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1))).sqrt).length := by
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,z,_,_,inj,square,norm,fits,equal,_,lcm,_⟩ :=
    primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  have a0 : grid ((d:ℤ)^2) u v 0 0-grid ((d:ℤ)^2) u v 1 1=u := by simp [grid]
  have b0 : grid ((d:ℤ)^2) u v 0 2-grid ((d:ℤ)^2) u v 1 1=v := by simp [grid]
  rw [lcm,Nat.sqrt_eq']
  exact triple_light_requires_six_split_factors (e:=d) (grid_lines ((d:ℤ)^2) u v) rfl inj square z norm
    (by simpa only [a0,b0] using fits) heavy sg (equal ▸ normal)

/-- The bound applies to an actual phase product of any positive finite order
and every nonzero integer multiple of the signed coefficient vector. -/
theorem finite_order_requires_six_split_factors {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool) {m : ℤ} (mn : m≠0) {order : ℕ} (op : 0<order)
    (rel : (∏ j, gaussPhase (w j)^(m*coefficient heavy sg j))^order=1) :
    6≤(splitPrimeFactors e).length := by
  let n (j : Fin 4) := (m*coefficient heavy sg j)*(order:ℤ)
  have one : (∏ j,gaussPhase (w j)^n j)=1 := by
    calc
      _ = ∏ j,(gaussPhase (w j)^(m*coefficient heavy sg j))^(order:ℤ) := by simp only [n,zpow_mul]
      _ = _ := by rw [Finset.prod_zpow,zpow_natCast,rel]
  have mem : (fun j => (n j:ℚ)) ∈ torsionRelations w :=
    Submodule.subset_span ⟨n,rfl,by rw [one,one_pow]⟩
  have multiple : (fun j => (n j:ℚ))=((m:ℚ)*(order:ℚ)) • (fun j => (coefficient heavy sg j:ℚ)) := by
    funext j
    simp only [n,Int.cast_mul,Int.cast_natCast,Pi.smul_apply,smul_eq_mul]
    ring
  rw [multiple] at mem
  have nonzero : (m:ℚ)*(order:ℚ)≠0 := mul_ne_zero (by exact_mod_cast mn) (by exact_mod_cast op.ne')
  exact triple_light_requires_six_split_factors lines center distinct sq w wn fit heavy sg
    (((torsionRelations w).smul_mem_iff nonzero).mp mem)

#print axioms six_factors_in_primitive_root
#print axioms finite_order_requires_six_split_factors
#print axioms shared_direction_isolated
#print axioms no_triple_light_at_double_depth
#print axioms triple_light_requires_six_split_factors
end MagicSquareCenter.DoubleDepthCorners
