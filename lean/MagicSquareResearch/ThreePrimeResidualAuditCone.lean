import MagicSquareResearch.ThreePrimeResidualAuditCensus
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! A strict multiplicative Farkas certificate over positive rationals.
Integer powers permit denominators. Published logarithmic bounds are
doubled on both sides before encoding, removing all half exponents. -/
namespace ThreePrimeResidual.AuditCone
open ThreePrimeResidual.Audit

abbrev V (n : ℕ) := Fin n → ℤ
def mon {n : ℕ} (x : Fin n → ℚ) (a : V n) : ℚ := ∏ i, x i ^ a i
private theorem mon_pos {n : ℕ} {x : Fin n → ℚ} (h : ∀ i, 0<x i) (a : V n) : 0<mon x a :=
  Finset.prod_pos (fun i _ => zpow_pos (h i) _)

private theorem mon_add {n : ℕ} {x : Fin n → ℚ} (h : ∀ i,0<x i) (a b : V n) :
    mon x (fun i => a i+b i) = mon x a * mon x b := by
  simp only [mon,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (h i).ne' _ _

structure Bound where
  lhs : V 3
  constant : V 6

def consts : Fin 6 → ℚ := ![2,3,241,433,1201,4201]
private theorem consts_pos (i) : 0 < consts i := by fin_cases i <;> decide

def Meets (x : Fin 3 → ℚ) (b : Bound) := mon x b.lhs < mon consts b.constant

def collect {n : ℕ} (f : Bound → V n) : List Bound → V n
  | [] => fun _ => 0
  | a::as => fun i => f a i + collect f as i

private theorem combination {x : Fin 3 → ℚ} (pos : ∀i,0<x i)
    (bs : List Bound) (hne : bs≠[]) (h : ∀ b∈bs, Meets x b) :
    mon x (collect Bound.lhs bs) < mon consts (collect Bound.constant bs) := by
  induction bs with
  | nil => contradiction
  | cons b rest ih =>
    have hb := h b (by simp)
    cases rest with
    | nil => simpa [collect,Meets] using hb
    | cons c cs =>
      have hr := ih (by simp) (fun d hd => h d (List.mem_cons_of_mem _ hd))
      change mon x (fun i => b.lhs i + _) < mon consts (fun i => b.constant i + _)
      rw [mon_add pos,mon_add consts_pos]
      exact (mul_lt_mul_of_pos_right hb (mon_pos pos _)).trans_le
        (mul_le_mul_of_nonneg_left hr.le (mon_pos consts_pos _).le)

structure Certificate where
  key : ℕ
  floors : Fin 3 → ℚ
  terms : List Bound

def checks (c : Certificate) : Bool :=
  !c.terms.isEmpty &&
  decide (∀ i, 0<c.floors i ∧ 0≤collect Bound.lhs c.terms i) &&
  decide (mon consts (collect Bound.constant c.terms) ≤ mon c.floors (collect Bound.lhs c.terms))

theorem sound (c : Certificate) (ok : checks c=true) (x : Fin 3 → ℚ)
    (floor_le : ∀i, c.floors i≤x i) : ¬ (∀b∈c.terms, Meets x b) := by
  intro valid
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  have pos := fun i => lt_of_lt_of_le (ok.1.2 i).1 (floor_le i)
  have nonempty : c.terms ≠ [] := by intro e; simp [e] at ok
  have less := combination pos c.terms nonempty valid
  have mono : mon c.floors (collect Bound.lhs c.terms) ≤ mon x (collect Bound.lhs c.terms) :=
    Finset.prod_le_prod (fun i _ => (zpow_pos (ok.1.2 i).1 _).le)
      (fun i _ => zpow_le_zpow_left₀ (ok.1.2 i).2 (ok.1.2 i).1.le (floor_le i))
  exact less.not_ge (le_trans ok.2 mono)

/-- The distinct numerical inequalities selected by the independent checker. -/
private def atom : Fin 54 → Bound := ![
  ⟨![4,-4,4], ![0,2,0,0,0,0]⟩,
  ⟨![4,4,-4], ![0,2,0,0,0,0]⟩,
  ⟨![8,-2,-2], ![1,0,0,0,0,0]⟩,
  ⟨![-8,4,4], ![0,2,0,0,0,0]⟩,
  ⟨![4,-4,4], ![2,0,0,0,0,0]⟩,
  ⟨![-8,4,4], ![2,0,0,0,0,0]⟩,
  ⟨![-4,-2,6], ![1,0,0,0,0,0]⟩,
  ⟨![16,0,-8], ![4,0,0,0,0,0]⟩,
  ⟨![-16,0,16], ![4,0,0,0,0,0]⟩,
  ⟨![4,4,-4], ![2,0,0,0,0,0]⟩,
  ⟨![-8,4,0], ![2,0,0,0,0,0]⟩,
  ⟨![4,0,-4], ![0,0,0,0,0,0]⟩,
  ⟨![-12,0,16], ![4,0,0,0,0,0]⟩,
  ⟨![4,0,-2], ![0,0,0,0,0,0]⟩,
  ⟨![-2,0,4], ![0,0,0,0,0,0]⟩,
  ⟨![8,-4,0], ![2,0,0,0,0,0]⟩,
  ⟨![-4,4,0], ![0,2,0,0,0,0]⟩,
  ⟨![8,4,-4], ![2,0,0,0,0,0]⟩,
  ⟨![-6,-4,8], ![2,0,0,0,0,0]⟩,
  ⟨![-4,2,-2], ![0,0,0,0,0,0]⟩,
  ⟨![-2,0,8], ![2,0,0,0,0,0]⟩,
  ⟨![-4,4,0], ![2,0,0,0,0,0]⟩,
  ⟨![-2,-4,8], ![2,0,0,0,0,0]⟩,
  ⟨![-6,0,8], ![2,0,0,0,0,0]⟩,
  ⟨![-4,6,-2], ![1,0,0,0,0,0]⟩,
  ⟨![-6,-2,8], ![2,0,0,0,0,0]⟩,
  ⟨![4,-2,-2], ![0,0,0,0,0,0]⟩,
  ⟨![-2,-2,8], ![2,0,0,0,0,0]⟩,
  ⟨![-2,8,-4], ![2,0,0,0,0,0]⟩,
  ⟨![-6,8,0], ![2,0,0,0,0,0]⟩,
  ⟨![-2,8,0], ![2,0,0,0,0,0]⟩,
  ⟨![8,0,-4], ![2,0,0,0,0,0]⟩,
  ⟨![4,-8,0], ![0,4,0,0,-2,0]⟩,
  ⟨![8,0,-2], ![2,0,0,0,0,0]⟩,
  ⟨![2,0,-2], ![0,0,0,0,0,0]⟩,
  ⟨![8,-4,-2], ![2,0,0,0,0,0]⟩,
  ⟨![8,-4,0], ![0,2,0,0,0,0]⟩,
  ⟨![4,0,-4], ![0,4,-2,0,0,0]⟩,
  ⟨![-8,-4,8], ![2,0,0,0,0,0]⟩,
  ⟨![0,-4,8], ![2,0,0,0,0,0]⟩,
  ⟨![-8,0,8], ![2,0,0,0,0,0]⟩,
  ⟨![8,4,-4], ![0,2,0,0,0,0]⟩,
  ⟨![-2,0,2], ![0,0,0,0,0,0]⟩,
  ⟨![8,-2,-2], ![2,0,0,0,0,0]⟩,
  ⟨![8,-2,-4], ![2,0,0,0,0,0]⟩,
  ⟨![-8,-2,8], ![2,0,0,0,0,0]⟩,
  ⟨![-16,16,0], ![4,0,0,0,0,0]⟩,
  ⟨![0,-2,8], ![2,0,0,0,0,0]⟩,
  ⟨![8,0,-4], ![0,2,0,0,0,0]⟩,
  ⟨![4,-4,0], ![2,0,0,0,0,0]⟩,
  ⟨![-2,4,0], ![0,0,0,0,0,0]⟩,
  ⟨![0,4,-2], ![0,0,0,0,0,0]⟩,
  ⟨![0,8,-4], ![2,0,0,0,0,0]⟩,
  ⟨![-8,8,-4], ![2,0,0,0,0,0]⟩]

private def entry (key : ℕ) (floors : Fin 3 → ℚ) (ids : List (Fin 54)) : Certificate :=
  ⟨key,floors,ids.map atom⟩

/-- Orbit keys identify the exact matrices in the census. Repetition
in the list of atoms records positive integral certificate weights. -/
def ledger : List Certificate := [
  entry 49 ![5,5,5] [19,2,20,20],
  entry 61 ![5,5,5] [2,2,2,2,22,10,10,10],
  entry 88 ![5,5,5] [0,1],
  entry 89 ![5,5,5] [19,2,20,20],
  entry 90 ![5,5,5] [2,3],
  entry 97 ![5,5,5] [6,1],
  entry 99 ![5,5,5] [6,1],
  entry 100 ![5,5,5] [4,1],
  entry 101 ![5,5,5] [18,1,1],
  entry 102 ![5,5,5] [2,5],
  entry 103 ![5,5,5] [18,1,1],
  entry 105 ![5,5,5] [18,1,1],
  entry 115 ![5,5,5] [6,1],
  entry 117 ![5,5,5] [6,1],
  entry 212 ![5,5,5] [26,26,26,26,30,20],
  entry 213 ![5,5,5] [19,2,20,20],
  entry 220 ![5,5,5] [26,26,26,26,26,24,24,24,27,27,27,27],
  entry 222 ![5,5,5] [26,26,26,26,26,24,24,24,27,27,27,27],
  entry 223 ![5,5,5] [22,9],
  entry 224 ![5,5,5] [2,2,28,18],
  entry 225 ![5,5,5] [2,2,2,2,22,10,10,10],
  entry 226 ![5,5,5] [2,2,28,18],
  entry 228 ![5,5,5] [2,2,28,18],
  entry 229 ![5,5,5] [2,2,2,2,22,10,10,10],
  entry 230 ![5,5,5] [2,2,28,18],
  entry 231 ![5,5,5] [22,17],
  entry 238 ![5,5,5] [26,26,26,26,26,24,24,24,27,27,27,27],
  entry 240 ![5,5,5] [26,26,26,26,26,24,24,24,27,27,27,27],
  entry 339 ![5,5,5] [11,11,11,12],
  entry 347 ![5,5,5] [18,10,13,13,13,13],
  entry 351 ![5,5,5] [15,21],
  entry 357 ![5,5,5] [7,8],
  entry 389 ![5,5,5] [13,14,14],
  entry 466 ![5,5,5] [2,2,24,6],
  entry 468 ![5,5,5] [2,2,24,6],
  entry 469 ![5,5,5] [6,9],
  entry 470 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 471 ![5,5,5] [2,5],
  entry 472 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 474 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 475 ![5,5,5] [2,2,2,6,10,10],
  entry 476 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 477 ![5,5,5] [6,6,17],
  entry 484 ![5,5,5] [2,2,24,6],
  entry 486 ![5,5,5] [2,2,24,6],
  entry 716 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 717 ![5,5,5] [15,16],
  entry 726 ![5,5,5] [2,2,24,6],
  entry 758 ![5,5,5] [2,3],
  entry 761 ![5,5,5] [19,19,2,2,23],
  entry 767 ![5,5,5] [6,9],
  entry 799 ![5,5,5] [19,19,2,2,23],
  entry 802 ![5,5,5] [26,26,26,26,29,23],
  entry 803 ![5,5,5] [19,19,2,2,23],
  entry 804 ![5,5,5] [26,26,26,26,29,23],
  entry 805 ![5,5,5] [19,19,2,2,23],
  entry 808 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 812 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 845 ![5,5,5] [19,19,2,2,23],
  entry 849 ![5,5,5] [2,2,2,6,10,10],
  entry 855 ![5,5,5] [7,8],
  entry 972 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 978 ![5,5,5] [2,2,2,2,2,2,2,2,2,2,2,24,24,24,24,24,25,25,25,25],
  entry 1222 ![5,5,5] [2,2,24,6],
  entry 1224 ![5,5,5] [2,2,24,6],
  entry 1742 ![5,5,5] [34,42],
  entry 1778 ![5,5,5] [19,33,6],
  entry 1780 ![5,5,5] [19,33,6],
  entry 1781 ![5,5,5] [4,1],
  entry 1782 ![5,5,5] [38,1,1],
  entry 1783 ![5,5,5] [31,5],
  entry 1784 ![5,5,5] [38,1,1],
  entry 1901 ![5,5,5] [26,24,47,47],
  entry 1903 ![5,5,5] [26,24,47,47],
  entry 1904 ![5,5,5] [39,9],
  entry 1905 ![5,5,5] [31,52,38],
  entry 1907 ![5,5,5] [31,52,38],
  entry 1938 ![5,5,5] [19,33,6],
  entry 1944 ![5,5,5] [19,33,6],
  entry 1946 ![5,5,5] [38,41],
  entry 1979 ![5,5,5] [26,24,47,47],
  entry 1985 ![5,5,5] [26,24,47,47],
  entry 1986 ![5,5,5] [39,9],
  entry 1987 ![5,5,5] [31,52,38],
  entry 1988 ![5,5,5] [15,21],
  entry 1989 ![5,5,5] [15,53,39],
  entry 2018 ![5,5,5] [19,33,6],
  entry 2020 ![5,5,5] [19,33,6],
  entry 2024 ![5,5,5] [19,33,6],
  entry 2026 ![5,5,5] [19,33,6],
  entry 2027 ![5,5,5] [31,5],
  entry 2070 ![5,5,5] [34,14],
  entry 2147 ![5,5,5] [43,43,24,6],
  entry 2149 ![5,5,5] [43,43,24,6],
  entry 2150 ![5,5,5] [6,9],
  entry 2151 ![5,5,5] [49,50],
  entry 2152 ![5,5,5] [35,5],
  entry 2155 ![17,5,73] [44,44,44,44,44,45,45,45,46],
  entry 2158 ![5,5,5] [6,9],
  entry 2165 ![5,5,5] [43,43,24,6],
  entry 2167 ![5,5,5] [43,43,24,6],
  entry 2313 ![5,5,5] [43,43,24,6],
  entry 2315 ![5,5,5] [26,26,45,51,51],
  entry 2316 ![5,5,5] [36,21],
  entry 2319 ![5,5,5] [24,24,45,45,48,48,48],
  entry 2321 ![5,5,5] [26,26,45,51,51],
  entry 2322 ![5,5,5] [6,9],
  entry 2331 ![5,5,5] [43,43,24,6],
  entry 2396 ![5,5,5] [6,9],
  entry 2398 ![5,5,5] [8,37,37,37,37],
  entry 2413 ![5,5,5] [43,43,24,6],
  entry 2439 ![5,5,5] [9,3,32],
  entry 2442 ![5,5,5] [40,9,9],
  entry 2444 ![5,5,5] [40,9,9],
  entry 2445 ![5,5,5] [4,9],
  entry 2480 ![5,5,5] [34,42],
  entry 2484 ![5,5,5] [40,37,37]]

def descentKey := 2483
def residual : List ℕ := [348,844,1906,2028,2029,2030,2153,2156,2157,2397,2399,2402,2485,2522,2525,2565]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verified : ledger.all checks = true := by decide +kernel

/-- The 117 certified keys, the single complementary-axis key, and the
16 residual keys partition the entire pinned catalogue without repetition. -/
theorem partition :
    ledger.length=117 ∧ residual.length=16 ∧
    let allKeys := (ledger.map Certificate.key) ++ descentKey :: residual
    allKeys.Nodup ∧ codes.all allKeys.contains = true ∧ allKeys.all codes.contains = true := by decide +kernel

theorem excluded_given_bounds (c : Certificate) (hc : c ∈ ledger) (x : Fin 3 → ℚ)
    (floor_le : ∀i,c.floors i ≤ x i) : ¬ (∀ b∈c.terms, Meets x b) :=
  sound c (List.all_eq_true.mp verified c hc) x floor_le

#print axioms partition
#print axioms excluded_given_bounds
end ThreePrimeResidual.AuditCone
