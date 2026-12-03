import MagicSquareResearch.Circle34225OtherMasks

/-! Local squareclass rows of the two quartics with one common primitive parameter. -/
namespace Circle34225Other
open MagicSquareCircle289Twist (products mem_products)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def leftPrimes (d : ℕ) := [3,5,19,37] ++ [7,17,233].filter (fun p => d%p=0)
def rightPrimes (d : ℕ) := [2,5,11,37] ++ [7,17,233].filter (fun p => d%p=0)
def accepted (d k l : ℕ) := localPass 32 (forms d k l) &&
  localPass 9 (forms d k l) &&
  localPass 25 (forms d k l) &&
  localPass 7 (forms d k l) &&
  localPass 11 (forms d k l) &&
  localPass 13 (forms d k l) &&
  localPass 17 (forms d k l) &&
  localPass 19 (forms d k l) &&
  localPass 41 (forms d k l)
def short (d k l : ℕ) : Bool := (d==1 && k==1 && l==1) || (d==27727 && k==43105 && (l==2035 || l==25630))

theorem membership {d k l : ℕ} (dd : d∈magnitudes) (sk : Squarefree k) (sl : Squarefree l)
    (kd : k∣d*10545) (ld : l∣d*130240) : k∈products (leftPrimes d) ∧ l∈products (rightPrimes d) := by
  have table : ∀ d ∈ magnitudes,
      (∀ p∈leftPrimes d, p.Prime) ∧ (∀ p∈rightPrimes d, p.Prime) ∧
      d*10545 ∣ (leftPrimes d).prod^8 ∧ d*130240 ∣ (rightPrimes d).prod^8 := by decide +kernel
  obtain ⟨px,py,dx,dy⟩ := table d dd
  exact ⟨mem_products px ((sk.dvd_pow_iff_dvd (by decide : (8:ℕ)≠0)).mp (kd.trans dx)),
    mem_products py ((sl.dvd_pow_iff_dvd (by decide : (8:ℕ)≠0)).mp (ld.trans dy))⟩

theorem ok {d k l : ℕ} {m n : ℤ} (cp : IsCoprime m n) (r : Row d k l m n) : accepted d k l=true := by
  have H := row_forms r
  simp only [accepted,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨local_pass cp H (p:=2) (e:=5) (by decide) (by decide),local_pass cp H (p:=3) (e:=2) (by decide) (by decide)⟩,local_pass cp H (p:=5) (e:=2) (by decide) (by decide)⟩,local_pass cp H (p:=7) (e:=1) (by decide) (by decide)⟩,local_pass cp H (p:=11) (e:=1) (by decide) (by decide)⟩,local_pass cp H (p:=13) (e:=1) (by decide) (by decide)⟩,local_pass cp H (p:=17) (e:=1) (by decide) (by decide)⟩,local_pass cp H (p:=19) (e:=1) (by decide) (by decide)⟩,local_pass cp H (p:=41) (e:=1) (by decide) (by decide)⟩

end Circle34225Other
