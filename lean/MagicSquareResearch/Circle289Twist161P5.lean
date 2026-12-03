import MagicSquareResearch.Circle289Twist161Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.D161

private def plain5 (k : ℕ) : ℕ :=
  if k=1 then 19483219 else
  if k=2 then 12988813 else
  if k=3 then 12988813 else
  if k=5 then 1048609 else
  if k=6 then 19483219 else
  if k=7 then 12988813 else
  if k=10 then 33793 else
  if k=14 then 19483219 else
  if k=15 then 33793 else
  if k=17 then 12988813 else
  if k=21 then 19483219 else
  if k=23 then 12988813 else
  if k=30 then 1048609 else
  if k=34 then 19483219 else
  if k=35 then 33793 else
  if k=42 then 12988813 else
  if k=46 then 19483219 else
  if k=51 then 19483219 else
  if k=69 then 19483219 else
  if k=70 then 1048609 else
  if k=85 then 33793 else
  if k=105 then 1048609 else
  if k=115 then 33793 else
  if k=119 then 19483219 else
  if k=138 then 12988813 else
  if k=161 then 19483219 else
  if k=210 then 33793 else
  if k=230 then 1048609 else
  if k=238 then 12988813 else
  if k=255 then 1048609 else
  if k=322 then 12988813 else
  if k=345 then 1048609 else
  if k=357 then 12988813 else
  if k=391 then 19483219 else
  if k=483 then 12988813 else
  if k=595 then 1048609 else
  if k=690 then 33793 else
  if k=782 then 12988813 else
  if k=805 then 1048609 else
  if k=966 then 19483219 else
  if k=1173 then 12988813 else
  if k=1610 then 33793 else
  if k=1785 then 33793 else
  if k=1955 then 1048609 else
  if k=2415 then 33793 else
  if k=2737 then 12988813 else
  if k=4830 then 1048609 else
  if k=5474 then 19483219 else
  if k=5865 then 33793 else
  if k=8211 then 19483219 else
  if k=13685 then 33793 else
  if k=41055 then 1048609 else
  0

private def first5 (k : ℕ) : ℕ :=
  if k=1 then 9741625 else
  if k=23 then 6494422 else
  if k=7 then 6494422 else
  if k=161 then 9741625 else
  if k=5 then 16777744 else
  if k=115 then 540688 else
  if k=35 then 540688 else
  if k=805 then 16777744 else
  if k=3 then 6494422 else
  if k=69 then 9741625 else
  if k=21 then 9741625 else
  if k=483 then 6494422 else
  if k=15 then 540688 else
  if k=345 then 16777744 else
  if k=105 then 16777744 else
  if k=2415 then 540688 else
  if k=2 then 6494422 else
  if k=46 then 9741625 else
  if k=14 then 9741625 else
  if k=322 then 6494422 else
  if k=10 then 540688 else
  if k=230 then 16777744 else
  if k=70 then 16777744 else
  if k=1610 then 540688 else
  if k=6 then 9741625 else
  if k=138 then 6494422 else
  if k=42 then 6494422 else
  if k=966 then 9741625 else
  if k=30 then 16777744 else
  if k=690 then 540688 else
  if k=210 then 540688 else
  if k=4830 then 16777744 else
  0

private def second5 (k : ℕ) : ℕ :=
  if k=1 then 9741625 else
  if k=23 then 6494422 else
  if k=17 then 6494422 else
  if k=391 then 9741625 else
  if k=7 then 6494422 else
  if k=161 then 9741625 else
  if k=119 then 9741625 else
  if k=2737 then 6494422 else
  if k=5 then 16777744 else
  if k=115 then 540688 else
  if k=85 then 540688 else
  if k=1955 then 16777744 else
  if k=35 then 540688 else
  if k=805 then 16777744 else
  if k=595 then 16777744 else
  if k=13685 then 540688 else
  if k=3 then 6494422 else
  if k=69 then 9741625 else
  if k=51 then 9741625 else
  if k=1173 then 6494422 else
  if k=21 then 9741625 else
  if k=483 then 6494422 else
  if k=357 then 6494422 else
  if k=8211 then 9741625 else
  if k=15 then 540688 else
  if k=345 then 16777744 else
  if k=255 then 16777744 else
  if k=5865 then 540688 else
  if k=105 then 16777744 else
  if k=2415 then 540688 else
  if k=1785 then 540688 else
  if k=41055 then 16777744 else
  0

def m5 : Masks 25 := ⟨plain5,first5,second5,[0]⟩

theorem sieve5 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (161) k j l) : possible m5 (161) k j l=true := by
  have ck : ∀ k ∈ K, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 25 (64*((161:ℤ):ZMod 25)) k (m5.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 25 (289*((161:ℤ):ZMod 25)) k (m5.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=5) (e:=2) (by decide) (by decide) m5 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.D161
