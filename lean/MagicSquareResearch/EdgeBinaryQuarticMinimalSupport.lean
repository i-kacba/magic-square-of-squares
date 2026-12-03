import MagicSquareResearch.EdgeBinaryQuarticSignedLift
import MagicSquareResearch.EdgeBinaryQuarticAllScales
import MagicSquareResearch.EdgeBinaryQuarticCornerQuotients

/-! A one-prime quartic support identifies the four full physical blocks. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open MagicSquares.Witness.SmoothEdge MagicSquares.Witness.EdgeSieve

/-- With one prime in each of four pairwise coprime factors, surjectivity
of the endpoint classes gives a bijection of full prime powers. -/
theorem one_prime_blocks_bijective {f : ℕ} (fp : 0 < f)
    (X : Fin 4 → ℕ) (Xpos : ∀ j, 1 < X j) (prod : (∏ j, X j)=f)
    (cop : Pairwise fun i j => (X i).Coprime (X j))
    (one : ∀ j, (X j).primeFactors.card=1)
    (label : f.primeFactors → Bool × Bool) (surj : Function.Surjective label) :
    ∃ P : Fin 4 → f.primeFactors, Function.Bijective P ∧ Function.Bijective (label ∘ P) ∧
      ∀ j, (X j).primeFactors = {(P j:ℕ)} ∧
        X j = (P j:ℕ)^f.factorization (P j) ∧ X j=signBlock label (label (P j)) := by
  classical
  have xnz (j : Fin 4) : X j ≠ 0 := by have := Xpos j; omega
  choose p hp using fun j => Finset.card_eq_one.mp (one j)
  have pd (j) : (p j).Prime ∧ p j ∣ X j := by
    have H := Nat.mem_primeFactors.mp (show p j ∈ (X j).primeFactors by rw [hp]; simp)
    exact ⟨H.1,H.2.1⟩
  have df (j) : X j ∣ f := by rw [←prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  let P (j : Fin 4) : f.primeFactors :=
    ⟨p j,Nat.mem_primeFactors.mpr ⟨(pd j).1,(pd j).2.trans (df j),fp.ne'⟩⟩
  have Ps : Function.Surjective P := by
    intro i
    obtain ⟨ip,idv,_⟩ := Nat.mem_primeFactors.mp i.property
    have toProd (q : ℕ) (D : q∣f) : q∣∏ j, X j := by rwa [prod]
    obtain ⟨j,_,dj⟩ := (ip.prime.dvd_finsetProd_iff X).mp (toProd _ idv)
    have H : (i:ℕ) ∈ (X j).primeFactors := Nat.mem_primeFactors.mpr ⟨ip,dj,xnz _⟩
    rw [hp] at H
    exact ⟨j,Subtype.val_injective (Finset.mem_singleton.mp H).symm⟩
  have Lb : Function.Bijective (label ∘ P) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj.comp Ps,by simp⟩
  have Pi : Function.Injective P := fun i j h => Lb.1 (congrArg label h)
  refine ⟨P,⟨Pi,Ps⟩,Lb,?_⟩
  intro j
  have de : f.factorization (p j)=(X j).factorization (p j) := by
    rw [←prod,Nat.factorization_prod_apply (fun x _ => xnz x)]
    apply Finset.sum_eq_single j
    · intro l _ ne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      exact (pd j).1.not_dvd_one ((cop ne.symm).gcd_eq_one ▸ Nat.dvd_gcd (pd j).2 h)
    · simp
  have xeq : X j=(p j)^f.factorization (p j) := by
    calc
      X j = ∏ q ∈ (X j).primeFactors, q^(X j).factorization q :=
        Nat.prod_primeFactors_pow_factorization (xnz _)
      _ = (p j)^(X j).factorization (p j) := by rw [hp,Finset.prod_singleton]
      _ = _ := by rw [de]
  have filter : Finset.univ.filter (fun i : f.primeFactors => label i=label (P j)) = {P j} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_singleton,Finset.mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨l,rfl⟩ := Ps i
      have eq : l=j := Lb.1 h
      rw [eq]
    · rintro rfl
      rfl
  exact ⟨hp j,xeq,by rw [signBlock,filter,Finset.prod_singleton]; exact xeq⟩

/-- Removing the complete physical block leaves equal-norm coprime
corner quotients, so the balanced relation gives the sharper bound. -/
theorem physical_sign_block_balanced_bound {f : ℕ} {a b : ℤ} (fp : 0 < f)
    (edge : a+b=24*(f : ℤ)^2) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (prim : Primitive (grid ((e : ℤ)^2) a b))
      (inj : (grid ((e : ℤ)^2) a b).Injective2)
      (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
      (w u : Fin 4 → G) (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ j, normZ (w j) = (e : ℤ)^2) →
      (∀ j, offset (w j) = directions a b j) →
      (∀ i, normZ (π i) = (i : ℕ)) → (∀ i j, idx i j ≤ 2*e.factorization i) →
      (∀ j, (u j).norm.natAbs = 1 ∧ w j = u j * columnWords π (fun i => e.factorization i) idx j) →
      ∀ s, (signBlock (endpointClass he fe idx 3) s)^4 < 50*f^2 := by
  intro e he fe prim inj sq w u π idx wn off norm bound words s
  have f0 : (f : ℚ) ≠ 0 := by exact_mod_cast fp.ne'
  have fixed : |normalizedCorner e (a+b)|=24/25 := by
    rw [normalizedCorner,edge]
    have E : (e : ℚ) = 5*(f : ℚ) := by dsimp [e]; push_cast; ring
    rw [E]
    push_cast
    rw [show 24*(f:ℚ)^2/(5*f)^2=24/25 by field_simp [f0]; ring, abs_of_pos (by norm_num)]
  have pair : EdgePole.EdgePair a b (a+b) (a-b) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨_,no5⟩ := EdgePole.primitive_fifth_support fp prim sq pair fixed
  let F := signBlock (endpointClass he fe idx 3) s
  obtain ⟨k,g,x,z,fk,_,gn,hx,hz,nx,nz,cg,cx,_⟩ :=
    corner_quotients_of_physical_block fp no5 prim inj sq fixed w u π idx wn off norm bound words s
  change f=F*k at fk
  change normZ g=(F:ℤ)^2 at gn
  have xS : orientedSquare true (w 0)=g^2*x^2 := by rw [←oriented_root_sq,hx,mul_pow]
  have zS : orientedSquare s.1 (w 1)=g^2*z^2 := by rw [←oriented_root_sq,hz,mul_pow]
  have nX : normZ (g^2*x^2) = ((e:ℤ)^2)^2 := by rw [←xS,oriented_square_norm,wn]
  have nZ : normZ (g^2*z^2) = ((e:ℤ)^2)^2 := by rw [←zS,oriented_square_norm,wn]
  have fit (j) : |offset (w j)|=|directions a b j| := congrArg abs (off j)
  have ft : ThreePrimeResidual.Physical.Fits w a b :=
    ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have distinct := (ThreePrimeResidual.MagicNumbers.magnitudes_of_fits inj ft).2
  have sep : |(g^2*x^2).im| ≠ |(g^2*z^2).im| := by
    rw [←xS,←zS,oriented_square_im,oriented_square_im]
    exact fun h => (by decide : (0:Fin 4)≠1) (distinct h)
  have ima : normZ g ∣ (g^2*(x^2+z^2)).im := by
    rw [mul_add,←xS,←zS,Zsqrtd.im_add,oriented_square_im,oriented_square_im,off,off]
    change normZ g ∣ a+b
    rw [edge,gn]
    refine ⟨24*(k:ℤ)^2,?_⟩
    rw [show (f:ℤ)=(F:ℤ)*(k:ℤ) by exact_mod_cast fk]
    ring
  have Q := balanced_edge_pair_bound (x:=x^2) (y:=z^2) (show 0<(e:ℤ)^2 by positivity)
    cg (cx.pow_right (n:=2)) (by rw [normZ_pow,normZ_pow,nx,nz]) nX nZ sep ima
  rw [gn] at Q
  have H : (F:ℤ)^4<50*(f:ℤ)^2 := by
    calc
      _ = ((F:ℤ)^2)^2 := by ring
      _ < 2*(e:ℤ)^2 := Q
      _ = _ := by dsimp [e]; ring
  exact_mod_cast H


/-- Four distinct primes in the cofactor force singleton supports in every
partition into four nontrivial pairwise coprime quartic factors. -/
theorem one_prime_blocks_of_card_four {f : ℕ} (fp : 0 < f)
    (X : Fin 4 → ℕ) (Xpos : ∀ j, 1 < X j) (prod : (∏ j, X j)=f)
    (cop : Pairwise fun i j => (X i).Coprime (X j))
    (card : f.primeFactors.card=4) : ∀ j, (X j).primeFactors.card=1 := by
  classical
  let p (j : Fin 4) := (X j).minFac
  have pn (j) : (p j).Prime := Nat.minFac_prime (by have := Xpos j; omega)
  have pd (j) : p j ∣ X j := Nat.minFac_dvd _
  have xd (j) : X j ∣ f := by rw [←prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  let P (j : Fin 4) : f.primeFactors :=
    ⟨p j,Nat.mem_primeFactors.mpr ⟨pn j,(pd j).trans (xd j),fp.ne'⟩⟩
  have I : Function.Injective P := by
    intro i j eq
    by_contra n
    have ep : p i=p j := congrArg Subtype.val eq
    exact (pn i).not_dvd_one ((cop n).gcd_eq_one ▸ Nat.dvd_gcd (pd i) (ep ▸ pd j))
  have J : Function.Surjective P :=
    ((Fintype.bijective_iff_injective_and_card P).mpr ⟨I,by simpa using card.symm⟩).2
  intro j
  have nz : X j ≠ 0 := by have := Xpos j; omega
  apply Finset.card_eq_one.mpr
  use p j
  ext q
  constructor
  · intro qm
    have ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
    let i : f.primeFactors := ⟨q,Nat.mem_primeFactors.mpr ⟨qp,qd.trans (xd j),fp.ne'⟩⟩
    obtain ⟨l,hl⟩ := J i
    have e : p l=q := congrArg Subtype.val hl
    have eq : l=j := by
      by_contra ne
      exact qp.not_dvd_one ((cop ne).gcd_eq_one ▸ Nat.dvd_gcd (e ▸ pd l) qd)
    exact Finset.mem_singleton.mpr (e.symm.trans (congrArg p eq))
  · intro h
    obtain rfl := Finset.mem_singleton.mp h
    exact Nat.mem_primeFactors.mpr ⟨pn j,pd j,nz⟩

/-- On the scaled board the four quartic factors, if supported on just
four primes, are exactly the four distinct physical sign blocks. -/
theorem ScaleClassFactorization.minimal_quartic_block_bijection {e : ℕ} {a b : ℤ}
    {d : Bool} {W : Fin 4 → G} (T : ScaleClassFactorization e a b d W)
    (X : Fin 4 → ℕ) (Xpos : ∀ j, 1 < X j) (prod : (∏ j, X j)=T.f)
    (cop : Pairwise fun i j => (X i).Coprime (X j))
    (card : T.f.primeFactors.card=4) :
    let he : 0<5*T.f := Nat.mul_pos (by decide) T.fp
    let fe : T.f∣5*T.f := dvd_mul_left _ _
    let label := endpointClass he fe T.idx 3
    ∃ P : Fin 4 → T.f.primeFactors, Function.Bijective P ∧ Function.Bijective (label ∘ P) ∧
      ∀ j, (X j).primeFactors = {(P j:ℕ)} ∧
        X j = (P j:ℕ)^T.f.factorization (P j) ∧ X j=signBlock label (label (P j)) ∧
        (X j)^4 < 50*T.f^2 := by
  intro he fe label
  obtain ⟨P,Pinj,Lin,PD⟩ := one_prime_blocks_bijective T.fp X Xpos prod cop
    (one_prime_blocks_of_card_four T.fp X Xpos prod cop card) label T.blocks.1
  refine ⟨P,Pinj,Lin,fun j => ⟨(PD j).1,(PD j).2.1,(PD j).2.2,?_⟩⟩
  rw [(PD j).2.2]
  exact physical_sign_block_balanced_bound T.fp T.edge T.primitive T.distinct T.square
    T.words T.units T.generators T.idx T.norm T.offset T.generator_norm T.bound T.factor (label (P j))

#print axioms one_prime_blocks_of_card_four
#print axioms ScaleClassFactorization.minimal_quartic_block_bijection

#print axioms one_prime_blocks_bijective
#print axioms physical_sign_block_balanced_bound

end MagicSquareCenter.EdgeBinaryQuartic
