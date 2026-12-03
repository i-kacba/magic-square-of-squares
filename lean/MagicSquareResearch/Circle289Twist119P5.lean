import MagicSquareResearch.Circle289Twist119Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.D119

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
  if k=30 then 1048609 else
  if k=34 then 19483219 else
  if k=35 then 33793 else
  if k=42 then 12988813 else
  if k=51 then 19483219 else
  if k=70 then 1048609 else
  if k=85 then 33793 else
  if k=102 then 12988813 else
  if k=105 then 1048609 else
  if k=119 then 19483219 else
  if k=170 then 1048609 else
  if k=210 then 33793 else
  if k=238 then 12988813 else
  if k=255 then 1048609 else
  if k=357 then 12988813 else
  if k=510 then 33793 else
  if k=595 then 1048609 else
  if k=714 then 19483219 else
  if k=1190 then 33793 else
  if k=1785 then 33793 else
  if k=3570 then 1048609 else
  0

private def first5 (k : ℕ) : ℕ :=
  if k=1 then 5477541 else
  if k=17 then 26043160 else
  if k=7 then 26043160 else
  if k=119 then 5477541 else
  if k=5 then 2164736 else
  if k=85 then 65602 else
  if k=35 then 65602 else
  if k=595 then 2164736 else
  if k=3 then 26043160 else
  if k=51 then 5477541 else
  if k=21 then 5477541 else
  if k=357 then 26043160 else
  if k=15 then 65602 else
  if k=255 then 2164736 else
  if k=105 then 2164736 else
  if k=1785 then 65602 else
  if k=2 then 26043160 else
  if k=34 then 5477541 else
  if k=14 then 5477541 else
  if k=238 then 26043160 else
  if k=10 then 65602 else
  if k=170 then 2164736 else
  if k=70 then 2164736 else
  if k=1190 then 65602 else
  if k=6 then 5477541 else
  if k=102 then 26043160 else
  if k=42 then 26043160 else
  if k=714 then 5477541 else
  if k=30 then 2164736 else
  if k=510 then 65602 else
  if k=210 then 65602 else
  if k=3570 then 2164736 else
  0

private def second5 (k : ℕ) : ℕ :=
  if k=1 then 5477541 else
  if k=17 then 26043160 else
  if k=7 then 26043160 else
  if k=119 then 5477541 else
  if k=5 then 2164736 else
  if k=85 then 65602 else
  if k=35 then 65602 else
  if k=595 then 2164736 else
  if k=3 then 26043160 else
  if k=51 then 5477541 else
  if k=21 then 5477541 else
  if k=357 then 26043160 else
  if k=15 then 65602 else
  if k=255 then 2164736 else
  if k=105 then 2164736 else
  if k=1785 then 65602 else
  0

def m5 : Masks 25 := ⟨plain5,first5,second5,[0]⟩

theorem sieve5 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (119) k j l) : possible m5 (119) k j l=true := by
  have ck : ∀ k ∈ K, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 25 (0) k (m5.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 25 (64*((119:ℤ):ZMod 25)) k (m5.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 25 (289*((119:ℤ):ZMod 25)) k (m5.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=5) (e:=2) (by decide) (by decide) m5 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.D119
