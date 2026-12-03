import MagicSquareResearch.ThreePrimeSharedEdgeJointPhaseNormalize
import MagicSquareResearch.ThreePrimeSharedEdgeJointPhaseSigns

/-! The seven phase orbits and their exceptional-edge tests on a board. -/
namespace ThreePrimeResidual.SharedEdge.JointPhase
open MagicSquareCenter
open Physical.Binary.ThreeBlock
open DoubleInterior (depths)
open JointInterior (FiniteReduction OppositeCorners)
open ThreePrimeResidual.SharedEdge.Balanced (Sign)
open EFEProjective (scalar)

def sharedY (t : Bool) (U V : QI) : ℚ := if t then V.im else U.im

def EdgeCurves (k : Fin 7) (t : Bool) (U V : QI) : Prop :=
  let A := U^2
  let B := V^2
  ((k=4 ∨ k=6) → t=false ∧
    ∃ h : ℚ, let T := val (firstSign k)*B.re; h^2= -64*T^3-28*T^2+60*T+33) ∧
  (k=5 → if t then ∃ h : ℚ, h^2=2*(8*B.re^4+B.re^3-7*B.re^2-B.re+1)
    else (2*B.im-A.im)^2*(7+A.re-8*B.im^2)=(1-A.re)*A.re^2)

def PhaseReduction (p q r : ℕ) (P Q X : G) : Prop :=
  ∃ (k : Fin 7) (g : Move) (t : Bool),
    let zw := rephased g (phase p P) (phase q Q)
    let U := pivotPhase zw.1 zw.2
    let V := legPhase zw.1 zw.2
    let H := normalized (((p:ℚ)*(q:ℚ))^2) X
    zw.1.norm=1 ∧ zw.2.norm=1 ∧
    (H=(if t then V else U) ∨ H=star (if t then V else U)) ∧
    sharedY t U V≠0 ∧
    evaluate zw.1 zw.2 (canonical k) (sharedY t U V)=0 ∧
    EdgeCurves k t U V ∧ (k=5 → r%16=1)

private theorem flip_twice (g b : Bool) : flip g (flip g b)=b := by
  cases g <;> cases b <;> rfl

private theorem moved_shared {Z W : QI} (g : Move) (a b : Bool) :
    ∃ p q : Bool, side Z a*side W b=
      side (rephased g Z W).1 p*side (rephased g Z W).2 q := by
  have E (z : QI) (f s : Bool) : side (side z (!f)) (flip f s)=side z s := by
    rw [←side_flip,flip_twice]
  rcases g with ⟨r,p,q,c,s⟩
  cases r
  · exact ⟨flip p a,flip q b,by simp [rephased,E]⟩
  · exact ⟨flip q b,flip p a,by simp [rephased,E,mul_comm]⟩

private theorem shared_forms (z w : QI) (a b : Bool) :
    ∃ t : Bool, (side z a*side w b)=(if t then legPhase z w else pivotPhase z w) ∨
      (side z a*side w b)=star (if t then legPhase z w else pivotPhase z w) := by
  cases a <;> cases b
  · exact ⟨false,Or.inr (by simp [side,pivotPhase,star_mul,mul_comm])⟩
  · exact ⟨true,Or.inl (by simp [side,legPhase])⟩
  · exact ⟨true,Or.inr (by simp [side,legPhase,star_mul,mul_comm])⟩
  · exact ⟨false,Or.inl (by simp [side,pivotPhase])⟩

private theorem norm_coords (U : QI) (H : U.norm=1) :
    (U^2).re^2+(U^2).im^2=1 ∧ U.im^2=(1-(U^2).re)/2 := by
  have K : (U^2).norm=1 := by rw [map_pow,H,one_pow]
  constructor
  · simp [QuadraticAlgebra.norm_def,sub_eq_add_neg,pow_two] at K ⊢
    linear_combination K
  · have G : U.re^2+U.im^2=1 := by
      simpa [QuadraticAlgebra.norm_def,sub_eq_add_neg,pow_two] using H
    simp [pow_two,QuadraticAlgebra.re_mul]
    nlinarith only [G]

private theorem canonical_edge_sign :
    ∀ (k : Fin 7) (g : Move), pivotEdge k=true →
      (move g (canonical k)).2.2 0≠(move g (canonical k)).2.2 1 → k=5 := by
  decide +kernel

private theorem edge_labels :
    ∀ k : Fin 7, (k=4 ∨ k=5 ∨ k=6) → pivotEdge k=true := by decide +kernel

private theorem curve_checks {k : Fin 7} {z w : QI} {t : Bool}
    (Z : z.norm=1) (W : w.norm=1) (Y0 : sharedY t (pivotPhase z w) (legPhase z w)≠0)
    (F : evaluate z w (canonical k) (sharedY t (pivotPhase z w) (legPhase z w))=0)
    (S : t=true → pivotEdge k=true → k=5) :
    EdgeCurves k t (pivotPhase z w) (legPhase z w) := by
  let U := pivotPhase z w
  let V := legPhase z w
  let Y := sharedY t U V
  have NU : U.norm=1 := by simp [U,pivotPhase,map_mul,Z,W]
  have NV : V.norm=1 := by simp [V,legPhase,map_mul,QuadraticAlgebra.norm_star,Z,W]
  have CU := norm_coords U NU
  have CV := norm_coords V NV
  have same (s : ℚ) (H : s^2=1)
      (test0 : test ![V^2,star (V^2),U^2] ![s,s,1] Y=0)
      (k0 : k≠5) (kE : pivotEdge k=true) :
      t=false ∧ ∃ h : ℚ, h^2= -64*(s*(V^2).re)^3-28*(s*(V^2).re)^2+60*(s*(V^2).re)+33 := by
    have t0 : t=false := by
      cases t
      · rfl
      · exact (k0 (S rfl kE)).elim
    refine ⟨t0,?_⟩
    rw [edge_same_factor s Y H] at test0
    have YY : Y=U.im := by simp [Y,sharedY,t0]
    rw [YY] at test0
    exact same_mismatched_cubic CU.1 CV.1 CU.2 (by rwa [←YY]) H test0
  change EdgeCurves k t U V
  refine ⟨?_,?_⟩
  · intro h
    rcases h with rfl|rfl
    · have E : test ![V^2,star (V^2),U^2] ![1,1,1] Y=0 := by
        rw [evaluate,canonical_blocks,show pivotEdge 4=true by decide] at F
        have signs : (fun i => val ((canonical 4).2.2 i))=(![1,1,1] : Fin 3 → ℚ) := by
          funext i
          fin_cases i <;> decide
        rw [signs] at F
        simpa [star_pow] using F
      exact same 1 (by decide) E (by decide) (by decide)
    · have E : test ![V^2,star (V^2),U^2] ![-1,-1,1] Y=0 := by
        rw [evaluate,canonical_blocks,show pivotEdge 6=true by decide] at F
        have signs : (fun i => val ((canonical 6).2.2 i))=(![-1,-1,1] : Fin 3 → ℚ) := by
          funext i
          fin_cases i <;> decide
        rw [signs] at F
        simpa [star_pow] using F
      exact same (-1) (by decide) E (by decide) (by decide)
  · intro h
    subst k
    have E : test ![V^2,star (V^2),U^2] ![1,-1,1] Y=0 := by
      rw [evaluate,canonical_blocks,show pivotEdge 5=true by decide] at F
      have signs : (fun i => val ((canonical 5).2.2 i))=(![1,-1,1] : Fin 3 → ℚ) := by
        funext i
        fin_cases i <;> decide
      rw [signs] at F
      simpa [star_pow] using F
    rw [edge_opposite_factor] at E
    cases t
    · simpa [sharedY,Y] using opposite_mismatched_form CV.1 CU.2 (by simpa [sharedY,Y] using E)
    · have vn : V.im≠0 := by simpa [V,sharedY] using Y0
      simpa only [if_true,if_pos (show true=true from rfl)] using
        opposite_matched_quartic CU.1 CV.1 CV.2 vn (by simpa [sharedY,Y] using E)

private theorem test_im_square {B : Fin 3 → QI} {e : Fin 3 → ℚ} {v u : ℚ}
    (h : v^2=u^2) : test B e v=test B e u := by simp only [test,h]

set_option maxHeartbeats 1500000 in
theorem phase_reduction {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (qr : q≠r) {P Q X : G} (NP : normZ P=p) (NQ : normZ Q=q)
    (a b : Bool) (HX : X=(SharedCornerBalanced.side P a)^4*(SharedCornerBalanced.side Q b)^4)
    (X0 : X.im≠0) (F : FiniteReduction p q r P Q X) : PhaseReduction p q r P Q X := by
  obtain ⟨bp,bq,e,inj,S,_,_,raw,avoid,Rskew,f,checksP,checksQ⟩ := F
  let o : Orientation := (bp,bq,fun i => decide (e i=1))
  have enc (i : Fin 3) : val (o.2.2 i)=(e i:ℚ) := by
    rcases S i with h|h <;> simp [o,val,h]
  let k := orbit o
  obtain ⟨g,G⟩ := orbit_complete o inj
  change move g (canonical k)=o at G
  let z := phase p P
  let w := phase q Q
  let zw := rephased g z w
  let U := pivotPhase zw.1 zw.2
  let V := legPhase zw.1 zw.2
  let m : ℤ := ((p:ℤ)*(q:ℤ))^2
  let H := normalized (m:ℚ) X
  have m0 : m≠0 := by dsimp [m]; exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero))
  have mQ : (m:ℚ)≠0 := by exact_mod_cast m0
  have mCast : (m:ℚ)=((p:ℚ)*(q:ℚ))^2 := by dsimp only [m]; push_cast; rfl
  have en : ∀ i, blocks z w o i=normalized ((m:ℚ)^2) (JointInterior.reducedBlocks P Q bp bq i) := by
    intro i
    rw [mCast]
    exact normalized_blocks hp.ne_zero hq.ne_zero P Q o i
  have E := normalized_test (m:=m) (e:=e) m0
    (by simpa only [m,←pow_mul,Nat.reduceMul] using raw)
  have old0 : evaluate z w o H.im=0 := by
    unfold evaluate
    rw [funext en,funext enc]
    exact E
  have canonical0 : evaluate zw.1 zw.2 (canonical k) H.im=0 := by
    change evaluate (rephased g z w).1 (rephased g z w).2 (canonical k) H.im=0
    rw [←evaluate_move,G]
    exact old0
  have original : side z a*side w b=H := by
    rw [show H=normalized (m:ℚ) X from rfl, mCast, HX]
    exact phase_product hp.ne_zero hq.ne_zero P Q a b
  obtain ⟨p',q',E'⟩ := moved_shared g a b
  obtain ⟨t,choice⟩ := shared_forms zw.1 zw.2 p' q'
  have choice' : H=(if t then V else U) ∨ H=star (if t then V else U) := by
    have J := original.symm.trans E'
    exact choice.elim (fun h => Or.inl (J.trans h)) (fun h => Or.inr (J.trans h))
  have hh : H.im^2=(sharedY t U V)^2 := by
    rcases choice' with h|h <;> cases t <;> simp [h,sharedY]
  have H0 : H.im≠0 := by
    change (normalized (m:ℚ) X).im≠0
    simp only [normalized,EFEProjective.scalar_im,ofGaussian_im]
    exact mul_ne_zero (inv_ne_zero mQ) (by exact_mod_cast X0)
  have Y0 : sharedY t U V≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at hh
    exact pow_ne_zero _ H0 hh
  have result : evaluate zw.1 zw.2 (canonical k) (sharedY t U V)=0 := by
    unfold evaluate at canonical0 ⊢
    rwa [test_im_square hh] at canonical0
  have signR : t=true → pivotEdge k=true → k=5 := by
    intro t0 kE
    have Opp :
        (blocks z w o 0=V^2 ∧ blocks z w o 1=star (V^2)) ∨
        (blocks z w o 1=V^2 ∧ blocks z w o 0=star (V^2)) := by
      have move0 := blocks_move g (canonical k) z w 0
      have move1 := blocks_move g (canonical k) z w 1
      rw [G,canonical_blocks,kE,if_pos rfl] at move0 move1
      change blocks z w o 0= (![V^2,(star V)^2,U^2] : Fin 3 → QI)
        (if g.2.2.2.1 then cornerSwap 0 else 0) at move0
      change blocks z w o 1= (![V^2,(star V)^2,U^2] : Fin 3 → QI)
        (if g.2.2.2.1 then cornerSwap 1 else 1) at move1
      cases h : g.2.2.2.1
      · exact Or.inl ⟨by simpa [h] using move0,by simpa [h,star_pow] using move1⟩
      · exact Or.inr ⟨by simpa [h,cornerSwap] using move1,by simpa [h,cornerSwap,star_pow] using move0⟩
    have OppH :
        (blocks z w o 0=H^2 ∧ blocks z w o 1=star (H^2)) ∨
        (blocks z w o 1=H^2 ∧ blocks z w o 0=star (H^2)) := by
      rcases choice' with C|C
      · simp only [t0,if_true] at C
        simpa [C] using Opp
      · simp only [t0,if_true] at C
        rw [C,←star_pow,star_star]
        rcases Opp with ⟨hl,hr⟩|⟨hl,hr⟩
        · exact Or.inr ⟨hr,hl⟩
        · exact Or.inl ⟨hr,hl⟩
    have lift (i : Fin 3) (h : blocks z w o i=H^2) :
        JointInterior.reducedBlocks P Q bp bq i=X^2 := by
      apply normalized_injective (pow_ne_zero 2 mQ)
      rw [←en,←normalized_square]
      exact h
    have liftS (i : Fin 3) (h : blocks z w o i=star (H^2)) :
        JointInterior.reducedBlocks P Q bp bq i=(star X)^2 := by
      apply normalized_injective (pow_ne_zero 2 mQ)
      rw [←en,←normalized_square,normalized_star,←star_pow]
      exact h
    have rawOpp : OppositeCorners (JointInterior.reducedBlocks P Q bp bq) X := by
      rcases OppH with ⟨h,j⟩|⟨h,j⟩
      · exact Or.inl ⟨lift 0 h,liftS 1 j⟩
      · exact Or.inr ⟨lift 1 h,liftS 0 j⟩
    apply canonical_edge_sign k g kE
    rw [G]
    intro h
    have K := congrArg val h
    rw [enc,enc] at K
    exact avoid rawOpp (by exact_mod_cast K)
  have units := norm_rephased g (norm_phase hp.ne_zero NP) (norm_phase hq.ne_zero NQ)
  have mod16 (L : k=5) : r%16=1 :=
    opposite_sign_mod_sixteen hp hq hr pr qr (by have := Rskew.1; omega) NP NQ inj S L checksP checksQ
  refine ⟨k,g,t,units.1,units.2,?_,Y0,result,curve_checks units.1 units.2 Y0 result signR,mod16⟩
  simpa only [←mCast] using choice'

private theorem shared_nonzero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (po : p%2=1) (qo : q%2=1) {P Q : G} (NP : normZ P=p) (NQ : normZ Q=q) :
    (P^4*Q^4).im≠0 := by
  have N : normZ (P^4*Q^4)=(p:ℤ)^4*(q:ℤ)^4 := by rw [normZ_mul,normZ_pow,normZ_pow,NP,NQ]
  have Cop : EFEComposite.Primitive (P^4*Q^4) := EFEComposite.primitive_mul
    (FullPrime.primitive_gaussian_power hp po NP 4) (FullPrime.primitive_gaussian_power hq qo NQ 4)
    (by simpa only [normZ_pow,NP,NQ,Int.natAbs_pow,Int.natAbs_natCast] using
      (((Nat.coprime_primes hp hq).mpr pq).pow_left 4).pow_right 4)
  have O : Odd (normZ (P^4*Q^4)) := by
    rw [N]
    have a : Odd (p:ℤ) := by exact_mod_cast Nat.odd_iff.mpr po
    have b : Odd (q:ℤ) := by exact_mod_cast Nat.odd_iff.mpr qo
    exact a.pow.mul b.pow
  have C : 1<normZ (P^4*Q^4) := by
    rw [N]
    exact one_lt_mul_of_lt_of_le
      (one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by decide))
      (one_le_pow₀ (by exact_mod_cast hq.one_lt.le))
  simpa only [pow_one] using (EFEComposite.pow_off_axes Cop O C (n:=1) (by decide)).2

/-- The factorization and its sign restrictions hold on the original
eight-line integer square with the three stated interior indices. -/
theorem square_phase {g : Fin 3 → Fin 3 → ℤ} {line : ℤ} (lines : Lines g line)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 3 → ℕ} (H : Powers e p depths) (center : g 1 1=(e:ℤ)^2)
    {a : Fin 3 → G} {I : Indices} (N : ∀ i, normZ (a i)=p i)
    (bound : ∀ j i, I j i≤2*depths i)
    (rep : Represents a depths I (g 0 0 - g 1 1) (g 0 2 - g 1 1))
    {s : Fin 4} (sc : 2 ≤ s.val) (sp : I s 0=1 ∨ I s 0=3) (sq' : I s 1=1 ∨ I s 1=3)
    (sr : I s 2=1) :
    PhaseReduction (p 0) (p 1) (p 2) (a 0) (a 1)
      ((SharedCornerBalanced.side (a 0) (decide (I s 0=3)))^4*
        (SharedCornerBalanced.side (a 1) (decide (I s 1=3)))^4) := by
  let P := SharedCornerBalanced.side (a 0) (decide (I s 0=3))
  let Q := SharedCornerBalanced.side (a 1) (decide (I s 1=3))
  have parity := (ThreePrimeResidual.SharedEdge.square_remaining lines distinct sq H center N bound rep sc sp sq').2.2.1
  have O₀ : p 0%2=1 := by have := parity.1; omega
  have O₁ : p 1%2=1 := by have := parity.2.1; omega
  have pq : p 0≠p 1 := fun h => (by decide : (0:Fin 3)≠1) (H.different h)
  have X0 : (P^4*Q^4).im≠0 := shared_nonzero (H.prime 0) (H.prime 1) pq O₀ O₁
    ((SharedCornerBalanced.norm_side ..).trans (N 0)) ((SharedCornerBalanced.norm_side ..).trans (N 1))
  have pr : p 0≠p 2 := fun h => (by decide : (0:Fin 3)≠2) (H.different h)
  have qr : p 1≠p 2 := fun h => (by decide : (1:Fin 3)≠2) (H.different h)
  exact phase_reduction (H.prime 0) (H.prime 1) (H.prime 2) pr qr (N 0) (N 1) _ _ rfl X0
    (JointInterior.square_reduction lines distinct sq H center N bound rep sc sp sq' sr)

#print axioms phase_reduction
#print axioms square_phase
end ThreePrimeResidual.SharedEdge.JointPhase

