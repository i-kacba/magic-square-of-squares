import MagicSquareResearch.Circle289TwistNeg1Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.DNeg1

private def plain5 (k : ℕ) : ℕ :=
  if k=1 then 19483219 else
  if k=2 then 12988813 else
  if k=3 then 12988813 else
  if k=5 then 1048609 else
  if k=6 then 19483219 else
  if k=10 then 33793 else
  if k=15 then 33793 else
  if k=17 then 12988813 else
  if k=30 then 1048609 else
  if k=34 then 19483219 else
  if k=51 then 19483219 else
  if k=85 then 33793 else
  if k=255 then 1048609 else
  0

private def first5 (k : ℕ) : ℕ :=
  if k=1 then 5414053 else
  if k=5 then 67648 else
  if k=3 then 25979672 else
  if k=15 then 2099202 else
  if k=2 then 25979672 else
  if k=10 then 2099202 else
  if k=6 then 5414053 else
  if k=30 then 67648 else
  0

private def second5 (k : ℕ) : ℕ :=
  if k=1 then 5414053 else
  if k=17 then 25979672 else
  if k=5 then 67648 else
  if k=85 then 2099202 else
  if k=3 then 25979672 else
  if k=51 then 5414053 else
  if k=15 then 2099202 else
  if k=255 then 67648 else
  0

def m5 : Masks 25 := ⟨plain5,first5,second5,[0]⟩

theorem sieve5 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (-1) k j l) : possible m5 (-1) k j l=true := by
  have ck : ∀ k ∈ K, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 25 (64*((-1:ℤ):ZMod 25)) k (m5.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 25 (289*((-1:ℤ):ZMod 25)) k (m5.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=5) (e:=2) (by decide) (by decide) m5 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.DNeg1
