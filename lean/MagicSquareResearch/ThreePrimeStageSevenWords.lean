import MagicSquareResearch.ThreePrimeResidualAuditReduction

/-! The exact four Gaussian words for each stage-seven layout. -/
namespace ThreePrimeResidual.StageSeven

open Audit

inductive Row where
  | efc
  | eff
  | efe
  deriving DecidableEq

def Row.name : Row → String
  | .efc => "I2:0000/0110/*011"
  | .eff => "I2:0000/0100/0101"
  | .efe => "I2:0000/0101/011*"

def words (m : Row) (a b c : G) : Fin 4 → G :=
  match m with
  | .efc =>
    ![(star a)^4*((star b)^2*(c*star c)), (star a)^4*(b^2*(star c)^2),
      (a*(star a)^3)*(b^2*c^2), (star a)^4*((star b)^2*c^2)]
  | .eff =>
    ![(star a)^4*((star b)^2*(star c)^2), (star a)^4*(b^2*c^2),
      (a*(star a)^3)*((star b)^2*(star c)^2), (star a)^4*((star b)^2*c^2)]
  | .efe =>
    ![(star a)^4*((star b)^2*(star c)^2), (star a)^4*(b^2*c^2),
      (a*(star a)^3)*((star b)^2*c^2), (star a)^4*(b^2*(c*star c))]

private def weights : Row → Fin 3 → Fin 4 → ℤ
  | .efc => ![![-2,-2,-1,-2],![-1,1,1,-1],![0,-1,1,1]]
  | .eff => ![![-2,-2,-1,-2],![-1,1,-1,-1],![-1,1,-1,1]]
  | .efe => ![![-2,-2,-1,-2],![-1,1,-1,1],![-1,1,1,0]]

theorem words_eq (m : Row) (a b c : G) : namedWord m.name a b c = words m a b c := by
  have E : namedWeights m.name = weights m := by
    funext i j
    cases m <;> fin_cases i <;> fin_cases j <;> decide +kernel
  funext j
  rw [namedWord, E]
  cases m <;> fin_cases j <;>
    norm_num [words,weights,factor,Int.toNat,Matrix.cons_val_two,
      Matrix.cons_val_three] <;> ring

theorem kill_square {p : ℕ} {a : G} (P : Component p a) {n : ℕ}
    (hn : 0<n) : (P.f a^n)^2=0 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,P.kill,zero_pow hn.ne']


end ThreePrimeResidual.StageSeven
