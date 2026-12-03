import Mathlib

/-! The finite profile obstruction only needs column activity and separation. -/
namespace SquarefreeProfileCertificate

abbrev Profile := ℕ × ℕ × ℕ × ℕ

def profiles : List Profile :=
  [(0,1,1,1), (0,1,1,2), (1,1,1,1), (1,1,1,2),
   (1,1,2,2), (1,1,2,3), (1,2,2,3), (1,2,3,4)]

def normalize (a b c d : ℕ) : Profile :=
  let g := Nat.gcd (Nat.gcd a b) (Nat.gcd c d)
  (a/g,b/g,c/g,d/g)

/-- At least three entries of a row are nonzero. -/
abbrev Sparse (r : Fin 4 → ℤ) : Prop := ∃ k : Fin 4, ∀ j, j≠k → r j≠0

private def trit (t : Fin 3) : ℤ := (t.val:ℤ)-1

private def encoded (a b c d : Fin 3) : Fin 4 → ℤ := ![trit a,trit b,trit c,trit d]

abbrev dot (a b c d : ℕ) (r : Fin 4 → ℤ) : ℤ :=
  (a:ℤ)*r 0+(b:ℤ)*r 1+(c:ℤ)*r 2+(d:ℤ)*r 3

private abbrev everyRow (a b c d : ℕ) (P : (Fin 4 → ℤ) → Prop) : Prop :=
  ∀ i j k l : Fin 3, let r := encoded i j k l
  Sparse r → dot a b c d r=0 → P r

private abbrev obstruction (a b c d : ℕ) : Prop :=
  (∃ j : Fin 4, everyRow a b c d (fun r => r j=0)) ∨
  (∃ j l : Fin 4, j≠l ∧ ∃ neg : Bool,
    everyRow a b c d (fun r => r j=if neg then -r l else r l))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem table :
    ∀ a b c d : Fin 5, a≤b → b≤c → c≤d → d≠0 →
      normalize a.val b.val c.val d.val ∈ profiles ∨ obstruction a.val b.val c.val d.val := by
  decide +kernel

private theorem represents (r : Fin 4 → ℤ) (bound : ∀ j, |r j|≤1) :
    ∃ a b c d : Fin 3, encoded a b c d=r := by
  let code (j : Fin 4) : Fin 3 := ⟨(r j+1).toNat, by have := abs_le.mp (bound j); omega⟩
  have E (j : Fin 4) : trit (code j)=r j := by
    have := abs_le.mp (bound j)
    dsimp [trit,code]
    omega
  refine ⟨code 0,code 1,code 2,code 3,?_⟩
  funext j
  fin_cases j <;> first | exact E 0 | exact E 1 | exact E 2 | exact E 3

/-- For sorted coefficient magnitudes bounded by four, every profile outside
the list forces an inactive column or an equality up to sign. -/
theorem normalized_profile {ι : Type*} (R : ι → Fin 4 → ℤ)
    (bounds : ∀ i j, |R i j|≤1) (sparse : ∀ i, Sparse (R i))
    (active : ∀ j, ∃ i, R i j≠0)
    (separate : ∀ j l : Fin 4, j≠l → ¬((∀ i, R i j=R i l) ∨ ∀ i, R i j= -R i l))
    {a b c d : ℕ} (ab : a≤b) (bc : b≤c) (cd : c≤d) (top : d≤4) (nonzero : d≠0)
    (rel : ∀ i, dot a b c d (R i)=0) : normalize a b c d ∈ profiles := by
  have replay (P : (Fin 4 → ℤ) → Prop) (E : everyRow a b c d P) (i : ι) : P (R i) := by
    obtain ⟨p,q,r,s,eq⟩ := represents (R i) (bounds i)
    have H := E p q r s
    dsimp only at H
    rw [eq] at H
    exact H (sparse i) (rel i)
  rcases table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩
    ab bc cd (fun z => nonzero (congrArg Fin.val z)) with done | ⟨j,J⟩ | ⟨j,l,jl,neg,J⟩
  · exact done
  · obtain ⟨i,H⟩ := active j
    exact (H (replay (fun r => r j=0) J i)).elim
  · exfalso
    apply separate j l jl
    cases neg
    · exact Or.inl (replay (fun r => r j=r l) J)
    · exact Or.inr (replay (fun r => r j= -r l) J)

#print axioms normalized_profile
end SquarefreeProfileCertificate
