import MagicSquareResearch.Circle289Twist119Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.D119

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
  if k=30 then 4683813986578219009 else
  if k=34 then 1125921381941509 else
  if k=35 then 579020449867372553 else
  if k=42 then 288235878071927809 else
  if k=51 then 579020449867372553 else
  if k=70 then 18014677703327809 else
  if k=85 then 2319389130446938145 else
  if k=102 then 18014677703327809 else
  if k=105 then 144680414395695635 else
  if k=119 then 10412745103125807233 else
  if k=170 then 288235878071927809 else
  if k=210 then 1125921381941509 else
  if k=238 then 4683813986578219009 else
  if k=255 then 10412745103125807233 else
  if k=357 then 2319389130446938145 else
  if k=510 then 4683813986578219009 else
  if k=595 then 579020449867372553 else
  if k=714 then 288235878071927809 else
  if k=1190 then 18014677703327809 else
  if k=1785 then 144680414395695635 else
  if k=3570 then 1125921381941509 else
  0

private def first2 (k : ℕ) : ℕ :=
  if k=1 then 144680414395695635 else
  if k=17 then 144680414395695635 else
  if k=7 then 10412745103125807233 else
  if k=119 then 10412745103125807233 else
  if k=5 then 2319389130446938145 else
  if k=85 then 2319389130446938145 else
  if k=35 then 579020449867372553 else
  if k=595 then 579020449867372553 else
  if k=3 then 579020449867372553 else
  if k=51 then 579020449867372553 else
  if k=21 then 2319389130446938145 else
  if k=357 then 2319389130446938145 else
  if k=15 then 10412745103125807233 else
  if k=255 then 10412745103125807233 else
  if k=105 then 144680414395695635 else
  if k=1785 then 144680414395695635 else
  if k=2 then 1125921381941509 else
  if k=34 then 1125921381941509 else
  if k=14 then 4683813986578219009 else
  if k=238 then 4683813986578219009 else
  if k=10 then 288235878071927809 else
  if k=170 then 288235878071927809 else
  if k=70 then 18014677703327809 else
  if k=1190 then 18014677703327809 else
  if k=6 then 18014677703327809 else
  if k=102 then 18014677703327809 else
  if k=42 then 288235878071927809 else
  if k=714 then 288235878071927809 else
  if k=30 then 4683813986578219009 else
  if k=510 then 4683813986578219009 else
  if k=210 then 1125921381941509 else
  if k=3570 then 1125921381941509 else
  0

private def second2 (k : ℕ) : ℕ :=
  if k=1 then 648801475039920385 else
  if k=17 then 648801475039920385 else
  if k=7 then 4632022861459505344 else
  if k=119 then 4632022861459505344 else
  if k=5 then 1157452111266453520 else
  if k=85 then 1157452111266453520 else
  if k=35 then 289360725720433804 else
  if k=595 then 289360725720433804 else
  if k=3 then 289360725720433804 else
  if k=51 then 289360725720433804 else
  if k=21 then 1157452111266453520 else
  if k=357 then 1157452111266453520 else
  if k=15 then 4632022861459505344 else
  if k=255 then 4632022861459505344 else
  if k=105 then 648801475039920385 else
  if k=1785 then 648801475039920385 else
  0

def m2 : Masks 64 := ⟨plain2,first2,second2,[0, 4, 16, 36]⟩

theorem sieve2 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (119) k j l) : possible m2 (119) k j l=true := by
  have ck : ∀ k ∈ K, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 64 (0) k (m2.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 64 (64*((119:ℤ):ZMod 64)) k (m2.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 64 (289*((119:ℤ):ZMod 64)) k (m2.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=2) (e:=6) (by decide) (by decide) m2 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.D119
