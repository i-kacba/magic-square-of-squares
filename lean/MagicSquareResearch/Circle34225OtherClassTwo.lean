import MagicSquareResearch.Circle34225OtherClassSupport

/-! Local squareclass elimination on one secondary elliptic curve. -/
namespace Circle34225Other.Descent
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def teststrue (k j l : ℕ) := check 64 true k j l &&
  check 9 true k j l &&
  check 49 true k j l &&
  check 121 true k j l &&
  check 19 true k j l &&
  check 233 true k j l

theorem rowstrue {k j l : ℕ} (r : IntegralRow true k j l)
    (K : k∈products (psK true)) (J : j∈products (psJ true)) (L : l∈products (psL true))
    (eq : l=third k j) : goalRow true k j l=true := by
  have E : ∀ k∈products (psK true), ∀ j∈products (psJ true), third k j∈products (psL true) →
      teststrue k j (third k j)=true → goalRow true k j (third k j)=true := by decide +kernel
  subst l
  apply E k K j J L
  simp only [teststrue,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨small_sieve (p:=2) (e:=6) (by decide) (by decide) r,small_sieve (p:=3) (e:=2) (by decide) (by decide) r⟩,small_sieve (p:=7) (e:=2) (by decide) (by decide) r⟩,small_sieve (p:=11) (e:=2) (by decide) (by decide) r⟩,small_sieve (p:=19) (e:=1) (by decide) (by decide) r⟩,small_sieve (p:=233) (e:=1) (by decide) (by decide) r⟩


end Circle34225Other.Descent
