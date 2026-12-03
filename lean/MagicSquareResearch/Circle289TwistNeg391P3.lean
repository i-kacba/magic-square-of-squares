import MagicSquareResearch.Circle289TwistNeg391Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.DNeg391

private def plain3 (k : ℕ) : ℕ :=
  if k=1 then 147 else
  if k=2 then 293 else
  if k=3 then 9 else
  if k=5 then 293 else
  if k=6 then 65 else
  if k=10 then 147 else
  if k=15 then 65 else
  if k=17 then 293 else
  if k=23 then 293 else
  if k=30 then 9 else
  if k=34 then 147 else
  if k=46 then 147 else
  if k=51 then 65 else
  if k=69 then 65 else
  if k=85 then 147 else
  if k=102 then 9 else
  if k=115 then 147 else
  if k=138 then 9 else
  if k=170 then 293 else
  if k=230 then 293 else
  if k=255 then 9 else
  if k=345 then 9 else
  if k=391 then 147 else
  if k=510 then 65 else
  if k=690 then 65 else
  if k=782 then 293 else
  if k=1173 then 9 else
  if k=1955 then 293 else
  if k=2346 then 65 else
  if k=3910 then 147 else
  if k=5865 then 65 else
  if k=11730 then 9 else
  0

private def first3 (k : ℕ) : ℕ :=
  if k=1 then 105 else
  if k=23 then 178 else
  if k=17 then 178 else
  if k=391 then 105 else
  if k=5 then 178 else
  if k=115 then 105 else
  if k=85 then 105 else
  if k=1955 then 178 else
  if k=3 then 288 else
  if k=69 then 36 else
  if k=51 then 36 else
  if k=1173 then 288 else
  if k=15 then 36 else
  if k=345 then 288 else
  if k=255 then 288 else
  if k=5865 then 36 else
  if k=2 then 178 else
  if k=46 then 105 else
  if k=34 then 105 else
  if k=782 then 178 else
  if k=10 then 105 else
  if k=230 then 178 else
  if k=170 then 178 else
  if k=3910 then 105 else
  if k=6 then 36 else
  if k=138 then 288 else
  if k=102 then 288 else
  if k=2346 then 36 else
  if k=30 then 288 else
  if k=690 then 36 else
  if k=510 then 36 else
  if k=11730 then 288 else
  0

private def second3 (k : ℕ) : ℕ :=
  if k=1 then 105 else
  if k=23 then 178 else
  if k=17 then 178 else
  if k=391 then 105 else
  if k=5 then 178 else
  if k=115 then 105 else
  if k=85 then 105 else
  if k=1955 then 178 else
  if k=3 then 288 else
  if k=69 then 36 else
  if k=51 then 36 else
  if k=1173 then 288 else
  if k=15 then 36 else
  if k=345 then 288 else
  if k=255 then 288 else
  if k=5865 then 36 else
  0

def m3 : Masks 9 := ⟨plain3,first3,second3,[0]⟩

theorem sieve3 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (-391) k j l) : possible m3 (-391) k j l=true := by
  have ck : ∀ k ∈ K, Covers 9 (0) k (m3.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 9 (0) k (m3.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 9 (0) k (m3.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 9 (64*((-391:ℤ):ZMod 9)) k (m3.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 9 (289*((-391:ℤ):ZMod 9)) k (m3.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=3) (e:=2) (by decide) (by decide) m3 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.DNeg391
