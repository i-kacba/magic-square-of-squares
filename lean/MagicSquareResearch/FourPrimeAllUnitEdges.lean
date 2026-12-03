import MagicSquareResearch.FourPrimeAllUnitOrbit
import MagicSquareResearch.FourPrimeAllUnitDyadic

/-! The two edge columns partition the actual prime rows into agreements
and disagreements. Each product of prime norms is 1 modulo 8. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
open MagicSquareCenter

def edgeProduct (p : Fin 4 → ℕ) (U : Signs) (b : Bool) :=
  ∏ i, if (U 2 i ^^ U 3 i) = b then p i else 1

theorem edge_products {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (pure : ∀ j i, M j i≠1) : ∀ b, edgeProduct p (signs M) b % 8=1 := by
  let U := signs M
  let side2 i := side (U 2 i) (a i)
  let f (b : Bool) (i : Fin 4) := if (U 2 i ^^ U 3 i)=b then side2 i else 1
  let L := ∏ i, f false i
  let R := ∏ i, f true i
  have side3 (i) : f false i * star (f true i) = side (U 3 i) (a i) := by
    cases l : U 2 i <;> cases r : U 3 i <;> simp [f,side2,l,r,side]
  have sideBoth i : f false i * f true i=side2 i := by
    cases l : U 2 i <;> cases r : U 3 i <;> simp [f,l,r]
  have plus : L*R=halfWord a (M 2) := by
    simp only [L,R,←Finset.prod_mul_distrib,sideBoth,halfWord,side2,U,signs]
  have minus : L*star R=halfWord a (M 3) := by
    change (∏ i, f false i)*star (∏ i, f true i)=_
    rw [show star (∏ i, f true i)=∏ i, star (f true i) by simp [Fin.prod_univ_four,star_mul,mul_comm]]
    simp only [←Finset.prod_mul_distrib,side3,halfWord,U,signs]
  have norms b : normZ (∏ i, f b i)=(edgeProduct p U b:ℤ) := by
    have localN (i) : normZ (f b i)=((if (U 2 i ^^ U 3 i)=b then p i else 1:ℕ):ℤ) := by
      by_cases c : (U 2 i ^^ U 3 i)=b
      · simp only [f,if_pos c,side2,side_norm,A.norm]
      · simp [f,c,normZ]
    simp only [edgeProduct,Fin.prod_univ_four,Nat.cast_mul,normZ_mul,localN]
  have odd b : Odd (normZ (∏ i, f b i)) := by
    rw [norms,edgeProduct,Nat.cast_prod]
    have each (i : Fin 4) : Odd ((if (U 2 i ^^ U 3 i)=b then p i else 1:ℕ):ℤ) := by
      split_ifs
      · exact_mod_cast Nat.odd_iff.mpr (A.odd i)
      · simp
    rw [Fin.prod_univ_four]
    exact (((each 0).mul (each 1)).mul (each 2)).mul (each 3)
  have align (j) : |((halfWord a (M j))^4).im|=|directions x y j| := by
    simpa only [offset,←halfWord_sq a (pure j),←pow_mul] using S j
  obtain ⟨ce,X,Y⟩ := center_residue H A S pure
  have E := edge_split_residue (L:=L) (R:=R) (odd false) (odd true) X Y
    (by rw [plus]; exact align 2) (by rw [minus]; exact align 3)
  have rr : edgeProduct p U true%8=1 := by rw [norms] at E; exact_mod_cast E
  have tot : edgeProduct p U false*edgeProduct p U true=e := by
    rw [H.center,edgeProduct,edgeProduct,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases l : U 2 i <;> cases r : U 3 i <;> simp
  have both := congrArg (·%8) tot
  rw [Nat.mul_mod,rr,ce] at both
  intro b
  cases b
  · simpa only [mul_one,Nat.mod_mod] using both
  · exact rr

private def oddEdge (U : Signs) := ((List.finRange 4).countP (fun i => U 2 i ^^ U 3 i))%2

private theorem odd_switch {n U} (sw : Switched U n) : oddEdge U=oddEdge (named n) := by
  obtain ⟨t,u,r,c,h⟩ := sw
  have cancel (a b r s t : Bool) :
      ((a ^^ (r ^^ s)) ^^ (b ^^ (r ^^ t)))=((a ^^ b) ^^ (s ^^ t)) := by
    cases a <;> cases b <;> cases r <;> cases s <;> cases t <;> decide
  unfold oddEdge
  simp only [h,cancel]
  exact (by decide +kernel : ∀ (n : Fin 5) (t : Fin 24) (u : Fin 4) (b : Bool),
    ((List.finRange 4).countP (fun i => (relabel n t u 2 i ^^ relabel n t u 3 i) ^^ b))%2=
    ((List.finRange 4).countP (fun i => named n 2 i ^^ named n 3 i))%2) _ _ _ _

/-- All four primes in residue class 5 remove the second and fourth
representatives in the published ordering (zero-based indices 1 and 3). -/
theorem five_residues {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (pure : ∀ j i, M j i≠1) (five : ∀ i, p i%8=5) {n} (sw : Switched (signs M) n) :
    n≠1 ∧ n≠3 := by
  let U := signs M
  have e := edge_products H A S pure true
  let b i := U 2 i ^^ U 3 i
  have rem i : (if b i=true then p i else 1)%8 = (if b i then 5 else 1) := by
    cases b i <;> simp [five]
  let g (v : Fin 4 → Bool) := ∏ i, (if v i then 5 else 1 : ℕ)
  have tr : edgeProduct p U true%8=g b%8 := by
    change (∏ i, if b i=true then p i else 1)%8=_
    have E (i) : Nat.ModEq 8 (if b i=true then p i else 1) (if b i then 5 else 1) := by
      change _%8=_%8
      rw [rem]
      cases b i <;> decide
    simp only [g,Fin.prod_univ_four]
    exact (((E 0).mul (E 1)).mul (E 2)).mul (E 3)
  have one : g b%8=1 := tr ▸ e
  have tab : ∀ v : Fin 4 → Bool, g v%8=1 → ((List.finRange 4).countP v)%2=0 := by decide
  have O := tab b one
  change oddEdge (signs M)=0 at O
  rw [odd_switch sw] at O
  exact (by decide : ∀ n : Fin 5, oddEdge (named n)=0 → n≠1 ∧ n≠3) n O

/-- Direct entry point from the four coprime displacements of the original
primitive square. The same chosen factors and signs satisfy every conclusion. -/
theorem square_catalogue {g : Fin 3 → Fin 3 → ℤ} {t : ℤ} (lines : Lines g t)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 4 → ℕ} (center : g 1 1=(e:ℤ)^2) (H : Support e p)
    (units : ∀ j, (directions (g 0 0-g 1 1) (g 0 2-g 1 1) j).natAbs.Coprime e) :
    let x := g 0 0-g 1 1
    let y := g 0 2-g 1 1
    ∃ a M, Factors p a ∧ Aligned a M x y ∧ (∀ j i, M j i≠1) ∧
      (∃! n, Switched (signs M) n) ∧ e%8=1 ∧ 16∣x ∧ 16∣y ∧
      ∀ b, edgeProduct p (signs M) b%8=1 := by
  obtain ⟨a,M,A,S,_⟩ := square_signature lines prim distinct sq center H
  have P := (all_unit_iff H A S).mpr units
  have board := ((lines_iff g t).mp lines).2.trans
    (congrArg (fun m => grid m (g 0 0-g 1 1) (g 0 2-g 1 1)) center)
  obtain ⟨E,X,Y⟩ := center_residue H A S P
  exact ⟨a,M,A,S,P,physical_catalogue H A S (board ▸ distinct) P,E,X,Y,edge_products H A S P⟩

#print axioms square_catalogue
#print axioms center_residue
#print axioms edge_products
#print axioms five_residues
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
