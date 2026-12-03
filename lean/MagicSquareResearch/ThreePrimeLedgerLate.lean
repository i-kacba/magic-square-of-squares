import MagicSquareResearch.ThreePrimeLedgerResidual
import MagicSquareResearch.ThreePrimeStageFour
import MagicSquareResearch.ThreePrimeStageFive
import MagicSquareResearch.ThreePrimeStageSeven
import MagicSquareResearch.ThreePrimeRemainingFirst

/-! Physical exclusions for stages four, five and seven in the outstanding ledger. -/
namespace ThreePrimeResidual.Audit
open AuditCone Physical

def remainingAfterStages : List Certificate := remaining.filter fun t =>
  !(StageFour.stageFourKeys ++ StageFive.stageFiveKeys ++ StageSeven.stageSevenKeys ++ RemainingFirst.remainingFirstKeys).contains t.key

theorem remainingAfterStages_count : remainingAfterStages.length=3 := by decide +kernel

theorem remainingAfterStages_of_square {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : MagicSquareCenter.Lines g s) (prim : MagicSquareCenter.Primitive g)
    (sq : ∀ i j, MagicSquareCenter.PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (S : CertifiedSquare p q r (g 0 0-g 1 1) (g 0 2-g 1 1))
    {t : Certificate} (member : t∈remaining) (same : t.key=S.key) : t∈remainingAfterStages := by
  have E : g=MagicSquareCenter.grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) := by
    calc g = MagicSquareCenter.grid (g 1 1) _ _ := ((MagicSquareCenter.lines_iff g s).mp lines).2
         _ = _ := congrArg (fun n => MagicSquareCenter.grid n (g 0 0-g 1 1) (g 0 2-g 1 1)) center
  have split {v : ℕ} (prime : v.Prime) (dvd : v∣e) : v%4=1 :=
    MagicSquareCenter.primitive_center_prime_mod_four prime dvd (E ▸ prim) (E ▸ sq)
  have pd : p∣e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qd : q∣e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have rd : r∣e := by rw [he]; exact dvd_mul_left r _
  have p4 := split hp pd
  have q4 := split hq qd
  have r4 := split hr rd
  have f : S.key ∉ StageFour.stageFourKeys := StageFour.certified_square_avoids S hp hq hr pq pr qr p4 q4 r4
  have v : S.key ∉ StageFive.stageFiveKeys := StageFive.certified_square_avoids S hp hq hr pq pr qr p4 q4 r4
  have n : S.key ∉ StageSeven.stageSevenKeys := StageSeven.certified_square_avoids S hp hq hr pq pr qr p4 q4 r4
  have u : S.key ∉ RemainingFirst.remainingFirstKeys := by
    intro selected
    rcases S.lowerNorms with ⟨nb,nc⟩ | ⟨nb,nc⟩
    · exact RemainingFirst.excluded_of_key S.listed selected hp hq hr pq pr qr p4 q4 r4 S.ha nb nc S.signed
    · exact RemainingFirst.excluded_of_key S.listed selected hp hr hq pr pq qr.symm p4 r4 q4 S.ha nb nc S.signed
  exact List.mem_filter.mpr ⟨member,by simp [same,f,v,n,u]⟩

theorem remainingAfterStages_keys :
    remainingAfterStages.all (fun t => [339,357,855].contains t.key) = true := by decide +kernel

#print axioms remainingAfterStages_keys
#print axioms remainingAfterStages_count
#print axioms remainingAfterStages_of_square
end ThreePrimeResidual.Audit
