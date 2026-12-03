import MagicSquareResearch.Circle289Twist119Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.D119

private def plain3 (k : ℕ) : ℕ :=
  if k=1 then 147 else
  if k=2 then 293 else
  if k=3 then 9 else
  if k=5 then 293 else
  if k=6 then 65 else
  if k=7 then 147 else
  if k=10 then 147 else
  if k=14 then 293 else
  if k=15 then 65 else
  if k=17 then 293 else
  if k=21 then 9 else
  if k=30 then 9 else
  if k=34 then 147 else
  if k=35 then 293 else
  if k=42 then 65 else
  if k=51 then 65 else
  if k=70 then 147 else
  if k=85 then 147 else
  if k=102 then 9 else
  if k=105 then 65 else
  if k=119 then 293 else
  if k=170 then 293 else
  if k=210 then 9 else
  if k=238 then 147 else
  if k=255 then 9 else
  if k=357 then 65 else
  if k=510 then 65 else
  if k=595 then 147 else
  if k=714 then 9 else
  if k=1190 then 293 else
  if k=1785 then 9 else
  if k=3570 then 65 else
  0

private def first3 (k : ℕ) : ℕ :=
  if k=1 then 77 else
  if k=17 then 150 else
  if k=7 then 77 else
  if k=119 then 150 else
  if k=5 then 150 else
  if k=85 then 77 else
  if k=35 then 150 else
  if k=595 then 77 else
  if k=3 then 36 else
  if k=51 then 260 else
  if k=21 then 36 else
  if k=357 then 260 else
  if k=15 then 260 else
  if k=255 then 36 else
  if k=105 then 260 else
  if k=1785 then 36 else
  if k=2 then 150 else
  if k=34 then 77 else
  if k=14 then 150 else
  if k=238 then 77 else
  if k=10 then 77 else
  if k=170 then 150 else
  if k=70 then 77 else
  if k=1190 then 150 else
  if k=6 then 260 else
  if k=102 then 36 else
  if k=42 then 260 else
  if k=714 then 36 else
  if k=30 then 36 else
  if k=510 then 260 else
  if k=210 then 36 else
  if k=3570 then 260 else
  0

private def second3 (k : ℕ) : ℕ :=
  if k=1 then 77 else
  if k=17 then 150 else
  if k=7 then 77 else
  if k=119 then 150 else
  if k=5 then 150 else
  if k=85 then 77 else
  if k=35 then 150 else
  if k=595 then 77 else
  if k=3 then 36 else
  if k=51 then 260 else
  if k=21 then 36 else
  if k=357 then 260 else
  if k=15 then 260 else
  if k=255 then 36 else
  if k=105 then 260 else
  if k=1785 then 36 else
  0

def m3 : Masks 9 := ⟨plain3,first3,second3,[0]⟩

theorem sieve3 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (119) k j l) : possible m3 (119) k j l=true := by
  have ck : ∀ k ∈ K, Covers 9 (0) k (m3.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 9 (0) k (m3.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 9 (0) k (m3.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 9 (64*((119:ℤ):ZMod 9)) k (m3.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 9 (289*((119:ℤ):ZMod 9)) k (m3.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=3) (e:=2) (by decide) (by decide) m3 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.D119
