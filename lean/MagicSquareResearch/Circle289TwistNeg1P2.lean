import MagicSquareResearch.Circle289TwistNeg1Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.DNeg1

private def plain2 (k : ℕ) : ℕ :=
  if k=1 then 144680414395695635 else
  if k=2 then 1125921381941509 else
  if k=3 then 579020449867372553 else
  if k=5 then 2319389130446938145 else
  if k=6 then 18014677703327809 else
  if k=10 then 288235878071927809 else
  if k=15 then 10412745103125807233 else
  if k=17 then 144680414395695635 else
  if k=30 then 4683813986578219009 else
  if k=34 then 1125921381941509 else
  if k=51 then 579020449867372553 else
  if k=85 then 2319389130446938145 else
  if k=255 then 10412745103125807233 else
  0

private def first2 (k : ℕ) : ℕ :=
  if k=1 then 144680414395695635 else
  if k=5 then 2319389130446938145 else
  if k=3 then 579020449867372553 else
  if k=15 then 10412745103125807233 else
  if k=2 then 1125921381941509 else
  if k=10 then 288235878071927809 else
  if k=6 then 18014677703327809 else
  if k=30 then 4683813986578219009 else
  0

private def second2 (k : ℕ) : ℕ :=
  if k=1 then 72480946833654025 else
  if k=17 then 72480946833654025 else
  if k=5 then 1159835304859275280 else
  if k=85 then 1159835304859275280 else
  if k=3 then 289369489592847364 else
  if k=51 then 289369489592847364 else
  if k=15 then 5206231816222064704 else
  if k=255 then 5206231816222064704 else
  0

def m2 : Masks 64 := ⟨plain2,first2,second2,[0, 4, 16, 36]⟩

theorem sieve2 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (-1) k j l) : possible m2 (-1) k j l=true := by
  have ck : ∀ k ∈ K, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 64 (64*((-1:ℤ):ZMod 64)) k (m2.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 64 (289*((-1:ℤ):ZMod 64)) k (m2.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=2) (e:=6) (by decide) (by decide) m2 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.DNeg1
