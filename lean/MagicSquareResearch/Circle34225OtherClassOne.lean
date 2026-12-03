import MagicSquareResearch.Circle34225OtherBlock1
import MagicSquareResearch.Circle34225OtherBlock19
import MagicSquareResearch.Circle34225OtherBlock37
import MagicSquareResearch.Circle34225OtherBlock703

/-! Subset of the prime-support enumeration for the first elliptic curve. -/
namespace Circle34225Other.Descent
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem prelim {k j l : ℕ} (r : IntegralRow false k j l)
    (K : k∈products (psK false)) (J : j∈products (psJ false)) (L : l∈products (psL false))
    (eq : l=third k j) : (k,j,l)∈candidates := by
  have E : ∀ k∈products (psK false), ∃ c∈[1,19,37,703], ∃ v∈products [2,5,7,11,17], k=c*v := by decide +kernel
  obtain ⟨c,mem,v,vm,h⟩ := E k K
  have V : ValidK k := by
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact block1 v vm
    · exact block19 v vm
    · exact block37 v vm
    · exact block703 v vm
  subst l
  apply V j J L
  simp only [testsfalse,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨small_sieve (p:=2) (e:=5) (by decide) (by decide) r,small_sieve (p:=3) (e:=2) (by decide) (by decide) r⟩,small_sieve (p:=5) (e:=2) (by decide) (by decide) r⟩,small_sieve (p:=7) (e:=2) (by decide) (by decide) r⟩,small_sieve (p:=11) (e:=2) (by decide) (by decide) r⟩,small_sieve (p:=17) (e:=1) (by decide) (by decide) r⟩,small_sieve (p:=19) (e:=1) (by decide) (by decide) r⟩


end Circle34225Other.Descent
