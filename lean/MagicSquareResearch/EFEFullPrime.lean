import MagicSquareResearch.ExtremePrimeFrame

/-! Four possible full-prime fourth powers, at fixed exceptional generators,
for each of the four EFE matrices in Schwarz's residual table. -/
namespace ThreePrimeResidual.EFEFullPrime
open FullPrime

inductive Pattern | A | B | C | D deriving DecidableEq, Repr

def pWeight : Fin 4 → ℤ := ![-2,-2,-1,-2]
def qPositive : Pattern → Fin 4 → Bool
  | .A | .B => ![false,false,true,true]
  | .C | .D => ![false,true,false,true]
def rWeight : Pattern → Fin 4 → ℤ
  | .A => ![-1,1,0,-1]
  | .B => ![-1,1,-1,0]
  | .C => ![-1,-1,0,1]
  | .D => ![-1,1,0,-1]

def baseColumn (P : Pattern) (a c : G) (j : Fin 4) :=
  factor a 2 (pWeight j) * factor c 1 (rWeight P j)
def strippedColumn (P : Pattern) (a c : G) (j : Fin 4) :=
  strip (qPositive P j) (baseColumn P a c j)
def column (P : Pattern) (a b c : G) (j : Fin 4) :=
  factor a 2 (pWeight j) * factor b 1 (if qPositive P j then 1 else -1) * factor c 1 (rWeight P j)

private theorem eq_attach (P : Pattern) (a b c : G) (j : Fin 4) :
    column P a b c j=attach b (qPositive P j) (baseColumn P a c j) := by
  cases h : qPositive P j <;> simp [column,baseColumn,attach,h,factor] <;> ring

private theorem factor_odd {w : G} (h : Odd (normZ w)) (k j : ℤ) : Odd (normZ (factor w k j)) := by
  rw [factor,normZ_mul,normZ_pow,normZ_pow,normZ_star]
  exact h.pow.mul h.pow

def candidates (P : Pattern) (a c : G) : Finset ℕ :=
  Finset.univ.image (fun st : Bool × Bool => primitiveNorm (errorPlus (strippedColumn P a c) st.1 st.2))

theorem candidate_count (P : Pattern) (a c : G) : (candidates P a c).card ≤ 4 := by
  exact Finset.card_image_le.trans (by decide)

theorem exact_frame {q : ℕ} (hq : q.Prime) (qo : q%2=1) (P : Pattern) {a b c : G}
    (nb : normZ b=q) (ao : Odd (normZ a)) (co : Odd (normZ c)) :
    let d := fun j => offset (column P a b c j)
    let z := strippedColumn P a c
    Layout (d 0) (d 1) (d 2) (d 3) ↔
      ∃ s t v : Bool, let S := errorPlus z s t; let T := errorMinus z s v
        proj S T=0 ∧ primitiveNorm S=q^4 ∧ primitiveNorm T=q^4 ∧ proj (b^4) S=0 := by
  dsimp only
  simp only [eq_attach]
  apply full_prime_test hq qo nb
  intro j
  rw [baseColumn,normZ_mul]
  exact (factor_odd ao _ _).mul (factor_odd co _ _)

theorem candidate_of_layout {q : ℕ} (hq : q.Prime) (qo : q%2=1) (P : Pattern) {a b c : G}
    (nb : normZ b=q) (ao : Odd (normZ a)) (co : Odd (normZ c)) :
    let d := fun j => offset (column P a b c j)
    Layout (d 0) (d 1) (d 2) (d 3) → q^4 ∈ candidates P a c := by
  dsimp only
  intro h
  obtain ⟨s,t,v,_,hs,_,_⟩ := (exact_frame hq qo P nb ao co).mp h
  unfold candidates
  exact Finset.mem_image.mpr ⟨(s,t),Finset.mem_univ _,hs⟩

#print axioms exact_frame
#print axioms candidate_count
#print axioms candidate_of_layout
end ThreePrimeResidual.EFEFullPrime
