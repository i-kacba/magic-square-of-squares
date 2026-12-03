import MagicSquareResearch.Circle289TwistChart

/-! Prime supports for the upper-component descent classes. -/
namespace MagicSquareCircle289Twist.DNeg391

def K : List ℕ := products [2, 17, 23]
theorem memK {k : ℕ} (h : Squarefree k) (v : k ∣ (18496*(-391:ℤ)^2).natAbs) : k ∈ K := by
  apply mem_products (by decide +kernel : ∀ p ∈ [2, 17, 23], Nat.Prime p)
  exact (h.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp (v.trans (by decide +kernel))

def J : List ℕ := products [2, 3, 5, 17, 23]
theorem memJ {k : ℕ} (h : Squarefree k) (v : k ∣ (-14400*(-391:ℤ)^2).natAbs) : k ∈ J := by
  apply mem_products (by decide +kernel : ∀ p ∈ [2, 3, 5, 17, 23], Nat.Prime p)
  exact (h.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp (v.trans (by decide +kernel))

def L : List ℕ := products [3, 5, 17, 23]
theorem memL {k : ℕ} (h : Squarefree k) (v : k ∣ (65025*(-391:ℤ)^2).natAbs) : k ∈ L := by
  apply mem_products (by decide +kernel : ∀ p ∈ [3, 5, 17, 23], Nat.Prime p)
  exact (h.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp (v.trans (by decide +kernel))


end MagicSquareCircle289Twist.DNeg391
