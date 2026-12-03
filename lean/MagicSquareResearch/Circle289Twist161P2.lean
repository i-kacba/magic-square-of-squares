import MagicSquareResearch.Circle289Twist161Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.D161

private def plain2 (k : ℕ) : ℕ :=
  if k=1 then 144680414395695635 else
  if k=2 then 1125921381941509 else
  if k=3 then 579020449867372553 else
  if k=5 then 2319389130446938145 else
  if k=6 then 18014677703327809 else
  if k=7 then 10412745103125807233 else
  if k=10 then 288235878071927809 else
  if k=14 then 4683813986578219009 else
  if k=15 then 10412745103125807233 else
  if k=17 then 144680414395695635 else
  if k=21 then 2319389130446938145 else
  if k=23 then 10412745103125807233 else
  if k=30 then 4683813986578219009 else
  if k=34 then 1125921381941509 else
  if k=35 then 579020449867372553 else
  if k=42 then 288235878071927809 else
  if k=46 then 4683813986578219009 else
  if k=51 then 579020449867372553 else
  if k=69 then 2319389130446938145 else
  if k=70 then 18014677703327809 else
  if k=85 then 2319389130446938145 else
  if k=105 then 144680414395695635 else
  if k=115 then 579020449867372553 else
  if k=119 then 10412745103125807233 else
  if k=138 then 288235878071927809 else
  if k=161 then 144680414395695635 else
  if k=210 then 1125921381941509 else
  if k=230 then 18014677703327809 else
  if k=238 then 4683813986578219009 else
  if k=255 then 10412745103125807233 else
  if k=322 then 1125921381941509 else
  if k=345 then 144680414395695635 else
  if k=357 then 2319389130446938145 else
  if k=391 then 10412745103125807233 else
  if k=483 then 579020449867372553 else
  if k=595 then 579020449867372553 else
  if k=690 then 1125921381941509 else
  if k=782 then 4683813986578219009 else
  if k=805 then 2319389130446938145 else
  if k=966 then 18014677703327809 else
  if k=1173 then 2319389130446938145 else
  if k=1610 then 288235878071927809 else
  if k=1785 then 144680414395695635 else
  if k=1955 then 579020449867372553 else
  if k=2415 then 10412745103125807233 else
  if k=2737 then 144680414395695635 else
  if k=4830 then 4683813986578219009 else
  if k=5474 then 1125921381941509 else
  if k=5865 then 144680414395695635 else
  if k=8211 then 579020449867372553 else
  if k=13685 then 2319389130446938145 else
  if k=41055 then 10412745103125807233 else
  0

private def first2 (k : ℕ) : ℕ :=
  if k=1 then 144680414395695635 else
  if k=23 then 10412745103125807233 else
  if k=7 then 10412745103125807233 else
  if k=161 then 144680414395695635 else
  if k=5 then 2319389130446938145 else
  if k=115 then 579020449867372553 else
  if k=35 then 579020449867372553 else
  if k=805 then 2319389130446938145 else
  if k=3 then 579020449867372553 else
  if k=69 then 2319389130446938145 else
  if k=21 then 2319389130446938145 else
  if k=483 then 579020449867372553 else
  if k=15 then 10412745103125807233 else
  if k=345 then 144680414395695635 else
  if k=105 then 144680414395695635 else
  if k=2415 then 10412745103125807233 else
  if k=2 then 1125921381941509 else
  if k=46 then 4683813986578219009 else
  if k=14 then 4683813986578219009 else
  if k=322 then 1125921381941509 else
  if k=10 then 288235878071927809 else
  if k=230 then 18014677703327809 else
  if k=70 then 18014677703327809 else
  if k=1610 then 288235878071927809 else
  if k=6 then 18014677703327809 else
  if k=138 then 288235878071927809 else
  if k=42 then 288235878071927809 else
  if k=966 then 18014677703327809 else
  if k=30 then 4683813986578219009 else
  if k=690 then 1125921381941509 else
  if k=210 then 1125921381941509 else
  if k=4830 then 4683813986578219009 else
  0

private def second2 (k : ℕ) : ℕ :=
  if k=1 then 289360828791391270 else
  if k=23 then 2378746132542062851 else
  if k=17 then 289360828791391270 else
  if k=391 then 2378746132542062851 else
  if k=7 then 2378746132542062851 else
  if k=161 then 289360828791391270 else
  if k=119 then 2378746132542062851 else
  if k=2737 then 289360828791391270 else
  if k=5 then 4638778260893876290 else
  if k=115 then 1158040899734745106 else
  if k=85 then 4638778260893876290 else
  if k=1955 then 1158040899734745106 else
  if k=35 then 1158040899734745106 else
  if k=805 then 4638778260893876290 else
  if k=595 then 1158040899734745106 else
  if k=13685 then 4638778260893876290 else
  if k=3 then 1158040899734745106 else
  if k=69 then 4638778260893876290 else
  if k=51 then 1158040899734745106 else
  if k=1173 then 4638778260893876290 else
  if k=21 then 4638778260893876290 else
  if k=483 then 1158040899734745106 else
  if k=357 then 4638778260893876290 else
  if k=8211 then 1158040899734745106 else
  if k=15 then 2378746132542062851 else
  if k=345 then 289360828791391270 else
  if k=255 then 2378746132542062851 else
  if k=5865 then 289360828791391270 else
  if k=105 then 289360828791391270 else
  if k=2415 then 2378746132542062851 else
  if k=1785 then 289360828791391270 else
  if k=41055 then 2378746132542062851 else
  0

def m2 : Masks 64 := ⟨plain2,first2,second2,[0, 4, 16, 36]⟩

theorem sieve2 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (161) k j l) : possible m2 (161) k j l=true := by
  have ck : ∀ k ∈ K, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 64 (64*((161:ℤ):ZMod 64)) k (m2.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 64 (289*((161:ℤ):ZMod 64)) k (m2.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=2) (e:=6) (by decide) (by decide) m2 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.D161
