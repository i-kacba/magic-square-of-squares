import MagicSquareResearch.EdgeMinimalFirstBitBound

/-! The two same-first-bit allocations on a single signed 24/25 lift. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open MagicSquares.Witness.SmoothEdge MagicSquares.Witness.EdgeSieve

private theorem fixed_ratio {f : ℕ} (fp : 0 < f) {a b : ℤ}
    (edge : a+b=24*(f:ℤ)^2) :
    |normalizedCorner (5*f) (a+b)|=24/25 := by
  have f0 : (f : ℚ) ≠ 0 := by exact_mod_cast fp.ne'
  rw [normalizedCorner,edge]
  push_cast
  rw [show 24*(f:ℚ)^2/(5*f)^2=24/25 by field_simp [f0]; ring, abs_of_pos (by norm_num)]

/-- On one signed upper lift, if each quartic coordinate has one prime
and all endpoint classes occur, the square of each two-coordinate
product divides a single linear factor of its own two-corner quotient. -/
theorem first_bit_allocations_of_minimal_support {f : ℕ} {a b : ℤ} (fp : 0<f)
    (edge : a+b=24*(f:ℤ)^2) :
    let e := 5*f
    let he : 0<e := Nat.mul_pos (by decide) fp
    let fe : f ∣ e := dvd_mul_left _ _
    ∀ (prim : Primitive (grid ((e:ℤ)^2) a b))
      (inj : (grid ((e:ℤ)^2) a b).Injective2)
      (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
      (w u : Fin 4 → G) (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
      (wn : ∀ j, normZ (w j)=(e:ℤ)^2) (off : ∀ j, offset (w j)=directions a b j)
      (pn : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
      (words : ∀ j, (u j).norm.natAbs=1 ∧ w j=u j*columnWords π (fun l => e.factorization l) idx j)
      (t v R S U : ℚ) (sa sb sc : Bool),
      AffineCover upperCover (1309,85,385) (((a-b:ℤ):ℚ)/(f:ℚ)^2) t v →
      t=1309*R^4 → t+51=85*S^4 → t+4851=385*U^4 →
      signedA t v=((signInt sa*edgeProduct w:ℤ):ℚ)/(f:ℚ)^2 →
      signedB t v=((signInt sb*minusCorners w:ℤ):ℚ)/(f:ℚ)^2 →
      signedC t v=((signInt sc*plusCorners w:ℤ):ℚ)/(f:ℚ)^2 →
      let D := R.den
      let A := R.num.natAbs
      let B := S.num.natAbs/2
      let C := U.num.natAbs/2
      let m := D*A
      let n := B*C
      let label := endpointClass he fe idx 3
      let bit := decide (sb ≠ sc)
      f=m*n → 2∣S.num.natAbs → 2∣U.num.natAbs →
      Function.Surjective label →
      (∀ i : f.primeFactors, (i:ℕ)∣m → (label i).1=bit) →
      (∀ i : f.primeFactors, (i:ℕ)∣n → (label i).1=(!bit)) →
      (D.primeFactors.card=1 ∧ A.primeFactors.card=1 ∧
        B.primeFactors.card=1 ∧ C.primeFactors.card=1) →
      let alloc := fun (k F : ℕ) (b : Bool) =>
        ∃ (g x y : G) (s : Bool), normZ g=(F:ℤ)^2 ∧ w 0=g*x ∧
          orientedRoot b (w 1)=g*y ∧ normZ x=(5*(k:ℤ))^2 ∧ normZ y=(5*(k:ℤ))^2 ∧
          ((F^2:ℕ):G)∣linearFactor s x y
      alloc n m bit ∧ alloc m n (!bit) ∧ m^4≤100*n^2 ∧ n^4≤100*m^2 := by
  classical
  intro e he fe prim inj sq w u π idx wn off pn bound words t v R S U sa sb sc
    lift et es eu ea eb ec D A B C m n label bit prod bs cu surj hm hn one alloc
  let coord : Fin 4 → ℕ := ![D,A,B,C]
  have md : m∣f := prod ▸ dvd_mul_right m n
  have nd : n∣f := prod ▸ dvd_mul_left n m
  have dD : D∣f := (dvd_mul_right D A).trans md
  have dA : A∣f := (dvd_mul_left A D).trans md
  have dB : B∣f := (dvd_mul_right B C).trans nd
  have dC : C∣f := (dvd_mul_left C B).trans nd
  have singleton (j : Fin 4) :
      ∃ i : f.primeFactors, ∀ k : f.primeFactors, (k:ℕ)∣coord j ↔ k=i := by
    have d : coord j ∣ f := by fin_cases j <;> assumption
    have card : (coord j).primeFactors.card=1 := by
      fin_cases j
      · exact one.1
      · exact one.2.1
      · exact one.2.2.1
      · exact one.2.2.2
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp card
    have mem : p∈(coord j).primeFactors := hp ▸ Finset.mem_singleton_self p
    obtain ⟨pp,pd,z⟩ := Nat.mem_primeFactors.mp mem
    let i : f.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pd.trans d,fp.ne'⟩⟩
    refine ⟨i,fun k => ⟨?_,?_⟩⟩
    · intro kdiv
      have km : (k:ℕ)∈(coord j).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp k.property).1,kdiv,z⟩
      rw [hp,Finset.mem_singleton] at km
      exact Subtype.val_injective km
    · rintro rfl
      exact pd
  choose key hkey using singleton
  have covers (i : f.primeFactors) : ∃ j, (i:ℕ)∣coord j := by
    obtain ⟨pp,pf,_⟩ := Nat.mem_primeFactors.mp i.property
    have d : (i:ℕ)∣m*n := by rw [←prod]; exact pf
    rcases pp.dvd_mul.mp d with pm|pn'
    · rcases pp.dvd_mul.mp pm with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rcases pp.dvd_mul.mp pn' with h|h
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
  have onto : Function.Surjective (label ∘ key) := by
    intro s
    obtain ⟨i,tag⟩ := surj s
    obtain ⟨j,h⟩ := covers i
    exact ⟨j,((congrArg label ((hkey j i).mp h)).symm.trans tag)⟩
  have distinct := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,by decide⟩).1
  obtain ⟨hmn,hnm⟩ := first_bit_blocks_eq_of_support fp prod label bit hm hn
  have fixed := fixed_ratio fp edge
  have Epair : EdgePole.EdgePair a b (a+b) (a-b) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨mod8,no5⟩ := EdgePole.primitive_fifth_support fp prim sq Epair fixed
  have large (p : ℕ) (pp : p.Prime) (pf : p∣f) : 17≤p := by
    have p8 := mod8 p pp pf
    by_contra! h
    have peq : p=9 := by have := pp.two_le; omega
    exact (by decide : ¬Nat.Prime 9) (peq ▸ pp)
  have units (p : ℕ) (pp : p.Prime) (pf : p∣f) (j : Fin 4) (ne : j≠2) :
      (offset (w j):ZMod p) ≠ 0 := by
    have p5 : ¬p∣5 := fun d => no5 (((Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp d) ▸ pf)
    have den : offsetDens e a b 2 = (5:ℕ)^2 :=
      EdgeBinaryDenominator.den_of_24_25 (by simpa [directions] using fixed)
    have val := (EdgeBinaryDenominator.complementary_prime_at_edge he prim inj sq den
      pp (pf.trans fe) p5).2.2 j ne
    intro z
    have z' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp z
    rw [off,Int.natCast_dvd] at z'
    have hz := Int.natAbs_ne_zero.mpr (OffsetProductOverlap.direction_ne_zero inj j)
    have h := pp.factorization_pos_of_dvd hz z'
    omega
  have v0 : v≠0 := by
    intro z
    have ht := lift.1
    have h : 0<t*(t+51)*(t+4851) := by positivity
    exact h.ne' (by simpa [z] using lift.2.2.1.symm)
  have branches (p : ℕ) (pp : p.Prime) (pf : p∣f) :
      let E : ZMod p := ((signInt sa*edgeProduct w:ℤ):ZMod p)
      let H : ZMod p := ((signInt sc*plusCorners w:ℤ):ZMod p)
      (p∣D → H=E) ∧ (p∣A → H= -E) ∧ (p∣B → H=E) ∧ (p∣C → H= -E) := by
    intro E H
    let _ : Fact p.Prime := ⟨pp⟩
    have n0 : (normZ (w 3):ZMod p)=0 := by
      rw [wn,Int.cast_pow,Int.cast_natCast,(ZMod.natCast_eq_zero_iff e p).mpr (pf.trans fe),
        zero_pow (by decide)]
    have AZ : E≠0 := signed_edge_product_nonzero sa w n0 (units p pp pf 3 (by decide))
    obtain ⟨dp,ap,bp,cp,_⟩ := quartic_prime_groups_of_signed_lift pp (large p pp pf)
      fp pf AZ v0 lift.2.2.1 lift.2.2.2.1 et es eu ea eb ec
    exact ⟨fun d => (dp.mp d).2,fun d => (ap.mp d).2,
      fun d => (bp.mp (d.trans (Nat.div_dvd_of_dvd bs))).2,
      fun d => (cp.mp (d.trans (Nat.div_dvd_of_dvd cu))).2⟩
  have half (b₀ : Bool) (P Q : Fin 4) (ne : P≠Q)
      (factor : firstBitBlock label b₀=coord P*coord Q)
      (pos : ∀ p : ℕ, p.Prime → p∣f → p∣coord P →
        ((signInt sc*plusCorners w:ℤ):ZMod p)=((signInt sa*edgeProduct w:ℤ):ZMod p))
      (neg : ∀ p : ℕ, p.Prime → p∣f → p∣coord Q →
        ((signInt sc*plusCorners w:ℤ):ZMod p)=-((signInt sa*edgeProduct w:ℤ):ZMod p)) :
      alloc (firstBitBlock label (!b₀)) (firstBitBlock label b₀) b₀ ∧
        (firstBitBlock label b₀)^4≤100*(firstBitBlock label (!b₀))^2 := by
    let F := firstBitBlock label b₀
    let k := firstBitBlock label (!b₀)
    let s := firstBitLinearSign (label (key P)) sa sc true
    have inF (j : Fin 4) (d : coord j ∣ F) : (label (key j)).1=b₀ := by
      have pp := (Nat.mem_primeFactors.mp (key j).property).1
      obtain ⟨i,eq,h⟩ := (prime_dvd_first_bit_block fp pp label b₀).mp
        (((hkey j (key j)).mpr rfl).trans d)
      have I : i=key j := Subtype.val_injective eq
      simpa only [I] using h
    have fac : F=coord P*coord Q := factor
    have fstP := inF P (by rw [fac]; exact dvd_mul_right _ _)
    have fstQ := inF Q (by rw [fac]; exact dvd_mul_left _ _)
    have sndNe : (label (key Q)).2 ≠ (label (key P)).2 := by
      intro h
      exact ne.symm (distinct (Prod.ext (fstQ.trans fstP.symm) h))
    have sign_eq : firstBitLinearSign (label (key Q)) sa sc false=s := by
      have eP : label (key P) = (b₀,(label (key P)).2) := Prod.ext fstP rfl
      have eQ : label (key Q) = (b₀,!(label (key P)).2) := Prod.ext fstQ (Bool.eq_not_of_ne sndNe)
      dsimp only [s]
      rw [eQ,eP]
      exact first_bit_linear_sign_flip b₀ _ sa sc true
    obtain ⟨g,x,y,fk,gn,hx,hy,nx,ny,gco,xco⟩ :=
      corner_quotients_of_first_bit fp no5 prim inj sq fixed w u π idx wn off pn bound words b₀
    have same (p : ℕ) (pp : p.Prime) (pfF : p∣F) :
        ∃ E : G →+* ZMod p, (2:ZMod p)≠0 ∧ (normZ y:ZMod p)≠0 ∧
          E x=(signInt s:ZMod p)*E gaussianI*E y := by
      let _ : Fact p.Prime := ⟨pp⟩
      have pf := pfF.trans (show F∣f from ⟨k,fk⟩)
      have big := large p pp pf
      have c5 : (5:ZMod p)≠0 := by
        intro z
        have h := Nat.le_of_dvd (by decide : 0<5) ((ZMod.natCast_eq_zero_iff 5 p).mp z)
        omega
      have ck : (k:ZMod p)≠0 := by
        intro h
        have co := first_bit_blocks_coprime fp label b₀
        exact pp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd pfF ((ZMod.natCast_eq_zero_iff k p).mp h))
      have ny0 : (normZ y:ZMod p)≠0 := by
        rw [ny,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
        exact pow_ne_zero _ (mul_ne_zero c5 ck)
      obtain ⟨i,hi,tag⟩ := (prime_dvd_first_bit_block fp pp label b₀).mp pfF
      subst p
      have hy' : orientedRoot (label i).1 (w 1)=g*y := by rw [tag]; exact hy
      have divs : (i:ℕ)∣coord P ∨ (i:ℕ)∣coord Q := pp.dvd_mul.mp (fac ▸ pfF)
      rcases divs with d|d
      · have sign : firstBitLinearSign (label i) sa sc true=s := by
          rw [(hkey P i).mp d]
        have branch := pos _ pp pf d
        have H := first_bit_local_factor he fe edge i big w u π idx wn off words pn sa sc true
          hx hy' (nx.trans ny.symm) ny0 (units _ pp pf 0 (by decide)) (units _ pp pf 3 (by decide))
          (by simpa only [show signInt true = 1 from rfl, Int.cast_one,one_mul] using branch)
        simpa only [show endpointClass he fe idx 3 i = label i from rfl,sign] using H
      · have sign : firstBitLinearSign (label i) sa sc false=s := by
          rw [(hkey Q i).mp d,sign_eq]
        have branch := neg _ pp pf d
        have H := first_bit_local_factor he fe edge i big w u π idx wn off words pn sa sc false
          hx hy' (nx.trans ny.symm) ny0 (units _ pp pf 0 (by decide)) (units _ pp pf 3 (by decide))
          (by simpa only [show signInt false = -1 from rfl, Int.cast_neg,Int.cast_one,neg_one_mul] using branch)
        simpa only [show endpointClass he fe idx 3 i = label i from rfl,sign] using H
    obtain ⟨d,cap⟩ := first_bit_factor_bound fp edge off fk gn hx hy nx ny gco xco s same
    exact ⟨⟨g,x,y,s,gn,hx,hy,nx,ny,d⟩, cap⟩
  obtain ⟨M,MB⟩ := half bit 0 1 (by decide) hmn
    (fun p pp pf => (branches p pp pf).1)
    (fun p pp pf => (branches p pp pf).2.1)
  obtain ⟨N,NB⟩ := half (!bit) 2 3 (by decide) hnm
    (fun p pp pf => (branches p pp pf).2.2.1)
    (fun p pp pf => (branches p pp pf).2.2.2)
  rw [hmn,hnm] at M MB
  rw [Bool.not_not,hmn,hnm] at N NB
  exact ⟨M,N,MB,NB⟩

theorem height_le_of_pair_bounds {f m n : ℕ} (fp : 0<f) (p : f=m*n)
    (M : m^4≤100*n^2) (N : n^4≤100*m^2) : f≤100 := by
  have h : f^4 ≤ 100^2*f^2 := by
    rw [p,mul_pow,mul_pow]
    convert Nat.mul_le_mul M N using 1
    ring
  have j : f^2≤100^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=f^2) _ (by positivity)
    convert h using 1
    ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp j

#print axioms first_bit_allocations_of_minimal_support
#print axioms height_le_of_pair_bounds

end MagicSquareCenter.EdgeBinaryQuartic
