import MagicSquareResearch.Circle3721Masks
import MagicSquareResearch.Circle3721Ramified
import MagicSquareResearch.Circle3721Translate

/-! The complete upper-component squareclass list for both isogenous curves. -/
namespace Circle3721
open MagicSquareCircle289Twist (products)

private theorem rows1 {k j l : ℕ} (K : k∈products (firstPrimes []))
    (J : j∈products (secondPrimes [])) (L : l∈products (thirdPrimes []))
    (sq : IsSquare (k*j*l)) (r : IntegralRow (-1) k j l) :
    (k=1 ∧ j=1 ∧ l=1) ∨ (k=1 ∧ j=61 ∧ l=61) := by
  have E : ∀ k∈products (firstPrimes []), ∀ j∈products (secondPrimes []),
      ∀ l∈products (thirdPrimes []), IsSquare (k*j*l) →
      possible (autoMasks 32 (-1)) (-1) k j l = true →
      possible (autoMasks 9 (-1)) (-1) k j l = true →
      possible (autoMasks 25 (-1)) (-1) k j l = true →
      (k=1 ∧ j=1 ∧ l=1) ∨ (k=1 ∧ j=61 ∧ l=61) := by decide +kernel
  exact E k K j J l L sq
    (small_sieve (p:=2) (e:=5) (by decide) (by decide) r)
    (small_sieve (p:=3) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=5) (e:=2) (by decide) (by decide) r)

private theorem rows71 {k j l : ℕ} (K : k∈products (firstPrimes [71]))
    (J : j∈products (secondPrimes [71])) (L : l∈products (thirdPrimes [71]))
    (sq : IsSquare (k*j*l)) (r : IntegralRow (-71) k j l) :
    (k=1 ∧ j=1 ∧ l=1) ∨ (k=1 ∧ j=71 ∧ l=71) := by
  have E : ∀ k∈products (firstPrimes [71]), ∀ j∈products (secondPrimes [71]),
      ∀ l∈products (thirdPrimes [71]), IsSquare (k*j*l) →
      possible (autoMasks 64 (-71)) (-71) k j l = true →
      possible (autoMasks 9 (-71)) (-71) k j l = true →
      possible (autoMasks 25 (-71)) (-71) k j l = true →
      possible (autoMasks 11 (-71)) (-71) k j l = true →
      ramified k j l →
      (k=1 ∧ j=1 ∧ l=1) ∨ (k=1 ∧ j=71 ∧ l=71) := by decide +kernel
  exact E k K j J l L sq
    (small_sieve (p:=2) (e:=6) (by decide) (by decide) r)
    (small_sieve (p:=3) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=5) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=11) (e:=1) (by decide) (by decide) r) (ramified_sieve r)

theorem upper_classes : UpperClasses := by
  intro d u y hd hu hy
  rcases hd with H|H <;> subst d
  · obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,r,p,q,t,hp,hq,ht⟩ := upper_coordinates (D:=-1) hu hy
    rcases rows1 (member ks kd (by decide +kernel) (by decide +kernel)) (member js jd (by decide +kernel) (by decide +kernel))
      (member ls ld (by decide +kernel) (by decide +kernel)) sq r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Or.inl ⟨p,q,t,hp,hq,ht⟩
    · exact Or.inr (Or.inr ⟨rfl,p,q,t,hp,hq,ht⟩)
  · obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,r,p,q,t,hp,hq,ht⟩ := upper_coordinates (D:=-71) hu hy
    rcases rows71 (member ks kd (by decide +kernel) (by decide +kernel)) (member js jd (by decide +kernel) (by decide +kernel))
      (member ls ld (by decide +kernel) (by decide +kernel)) sq r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Or.inl ⟨p,q,t,hp,hq,ht⟩
    · exact Or.inr (Or.inl ⟨rfl,p,q,t,hp,hq,ht⟩)

#print axioms upper_classes
end Circle3721
