import MagicSquareResearch.Circle289TwistNeg391Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.DNeg391

private def plain5 (k : ℕ) : ℕ :=
  if k=1 then 19483219 else
  if k=2 then 12988813 else
  if k=3 then 12988813 else
  if k=5 then 1048609 else
  if k=6 then 19483219 else
  if k=10 then 33793 else
  if k=15 then 33793 else
  if k=17 then 12988813 else
  if k=23 then 12988813 else
  if k=30 then 1048609 else
  if k=34 then 19483219 else
  if k=46 then 19483219 else
  if k=51 then 19483219 else
  if k=69 then 19483219 else
  if k=85 then 33793 else
  if k=102 then 12988813 else
  if k=115 then 33793 else
  if k=138 then 12988813 else
  if k=170 then 1048609 else
  if k=230 then 1048609 else
  if k=255 then 1048609 else
  if k=345 then 1048609 else
  if k=391 then 19483219 else
  if k=510 then 33793 else
  if k=690 then 33793 else
  if k=782 then 12988813 else
  if k=1173 then 12988813 else
  if k=1955 then 1048609 else
  if k=2346 then 19483219 else
  if k=3910 then 33793 else
  if k=5865 then 33793 else
  if k=11730 then 1048609 else
  0

private def first5 (k : ℕ) : ℕ :=
  if k=1 then 5412007 else
  if k=23 then 25977626 else
  if k=17 then 25977626 else
  if k=391 then 5412007 else
  if k=5 then 2097218 else
  if k=115 then 67586 else
  if k=85 then 67586 else
  if k=1955 then 2097218 else
  if k=3 then 25977626 else
  if k=69 then 5412007 else
  if k=51 then 5412007 else
  if k=1173 then 25977626 else
  if k=15 then 67586 else
  if k=345 then 2097218 else
  if k=255 then 2097218 else
  if k=5865 then 67586 else
  if k=2 then 25977626 else
  if k=46 then 5412007 else
  if k=34 then 5412007 else
  if k=782 then 25977626 else
  if k=10 then 67586 else
  if k=230 then 2097218 else
  if k=170 then 2097218 else
  if k=3910 then 67586 else
  if k=6 then 5412007 else
  if k=138 then 25977626 else
  if k=102 then 25977626 else
  if k=2346 then 5412007 else
  if k=30 then 2097218 else
  if k=690 then 67586 else
  if k=510 then 67586 else
  if k=11730 then 2097218 else
  0

private def second5 (k : ℕ) : ℕ :=
  if k=1 then 5412007 else
  if k=23 then 25977626 else
  if k=17 then 25977626 else
  if k=391 then 5412007 else
  if k=5 then 2097218 else
  if k=115 then 67586 else
  if k=85 then 67586 else
  if k=1955 then 2097218 else
  if k=3 then 25977626 else
  if k=69 then 5412007 else
  if k=51 then 5412007 else
  if k=1173 then 25977626 else
  if k=15 then 67586 else
  if k=345 then 2097218 else
  if k=255 then 2097218 else
  if k=5865 then 67586 else
  0

def m5 : Masks 25 := ⟨plain5,first5,second5,[0]⟩

theorem sieve5 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (-391) k j l) : possible m5 (-391) k j l=true := by
  have ck : ∀ k ∈ K, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 25 (64*((-391:ℤ):ZMod 25)) k (m5.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 25 (289*((-391:ℤ):ZMod 25)) k (m5.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=5) (e:=2) (by decide) (by decide) m5 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.DNeg391
