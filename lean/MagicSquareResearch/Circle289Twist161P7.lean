import MagicSquareResearch.Circle289Twist161Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.D161

private def plain7 (k : ℕ) : ℕ :=
  if k=1 then 97518889569047 else
  if k=2 then 97518889569047 else
  if k=3 then 460998387053673 else
  if k=5 then 460998387053673 else
  if k=6 then 460998387053673 else
  if k=7 then 268451969 else
  if k=10 then 460998387053673 else
  if k=14 then 268451969 else
  if k=15 then 97518889569047 else
  if k=17 then 460998387053673 else
  if k=21 then 4432408346625 else
  if k=23 then 97518889569047 else
  if k=30 then 97518889569047 else
  if k=34 then 460998387053673 else
  if k=35 then 4432408346625 else
  if k=42 then 4432408346625 else
  if k=46 then 97518889569047 else
  if k=51 then 97518889569047 else
  if k=69 then 460998387053673 else
  if k=70 then 4432408346625 else
  if k=85 then 97518889569047 else
  if k=105 then 268451969 else
  if k=115 then 460998387053673 else
  if k=119 then 4432408346625 else
  if k=138 then 460998387053673 else
  if k=161 then 268451969 else
  if k=210 then 268451969 else
  if k=230 then 460998387053673 else
  if k=238 then 4432408346625 else
  if k=255 then 460998387053673 else
  if k=322 then 268451969 else
  if k=345 then 97518889569047 else
  if k=357 then 268451969 else
  if k=391 then 460998387053673 else
  if k=483 then 4432408346625 else
  if k=595 then 268451969 else
  if k=690 then 97518889569047 else
  if k=782 then 460998387053673 else
  if k=805 then 4432408346625 else
  if k=966 then 4432408346625 else
  if k=1173 then 97518889569047 else
  if k=1610 then 4432408346625 else
  if k=1785 then 4432408346625 else
  if k=1955 then 97518889569047 else
  if k=2415 then 268451969 else
  if k=2737 then 4432408346625 else
  if k=4830 then 268451969 else
  if k=5474 then 4432408346625 else
  if k=5865 then 460998387053673 else
  if k=8211 then 268451969 else
  if k=13685 then 268451969 else
  if k=41055 then 4432408346625 else
  0

private def first7 (k : ℕ) : ℕ :=
  if k=1 then 97518889585430 else
  if k=23 then 97518889585430 else
  if k=7 then 4398317060096 else
  if k=161 then 4398317060096 else
  if k=5 then 460998387070056 else
  if k=115 then 460998387070056 else
  if k=35 then 34359754881 else
  if k=805 then 34359754881 else
  if k=3 then 460998387070056 else
  if k=69 then 460998387070056 else
  if k=21 then 34359754881 else
  if k=483 then 34359754881 else
  if k=15 then 97518889585430 else
  if k=345 then 97518889585430 else
  if k=105 then 4398317060096 else
  if k=2415 then 4398317060096 else
  if k=2 then 97518889585430 else
  if k=46 then 97518889585430 else
  if k=14 then 4398317060096 else
  if k=322 then 4398317060096 else
  if k=10 then 460998387070056 else
  if k=230 then 460998387070056 else
  if k=70 then 34359754881 else
  if k=1610 then 34359754881 else
  if k=6 then 460998387070056 else
  if k=138 then 460998387070056 else
  if k=42 then 34359754881 else
  if k=966 then 34359754881 else
  if k=30 then 97518889585430 else
  if k=690 then 97518889585430 else
  if k=210 then 4398317060096 else
  if k=4830 then 4398317060096 else
  0

private def second7 (k : ℕ) : ℕ :=
  if k=1 then 97519158004502 else
  if k=23 then 97519158004502 else
  if k=17 then 460998655489128 else
  if k=391 then 460998655489128 else
  if k=7 then 4432674685056 else
  if k=161 then 4432674685056 else
  if k=119 then 270548993 else
  if k=2737 then 270548993 else
  if k=5 then 460998655489128 else
  if k=115 then 460998655489128 else
  if k=85 then 97519158004502 else
  if k=1955 then 97519158004502 else
  if k=35 then 270548993 else
  if k=805 then 270548993 else
  if k=595 then 4432674685056 else
  if k=13685 then 4432674685056 else
  if k=3 then 460998655489128 else
  if k=69 then 460998655489128 else
  if k=51 then 97519158004502 else
  if k=1173 then 97519158004502 else
  if k=21 then 270548993 else
  if k=483 then 270548993 else
  if k=357 then 4432674685056 else
  if k=8211 then 4432674685056 else
  if k=15 then 97519158004502 else
  if k=345 then 97519158004502 else
  if k=255 then 460998655489128 else
  if k=5865 then 460998655489128 else
  if k=105 then 4432674685056 else
  if k=2415 then 4432674685056 else
  if k=1785 then 270548993 else
  if k=41055 then 270548993 else
  0

def m7 : Masks 49 := ⟨plain7,first7,second7,[0]⟩

theorem sieve7 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (161) k j l) : possible m7 (161) k j l=true := by
  have ck : ∀ k ∈ K, Covers 49 (0) k (m7.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 49 (0) k (m7.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 49 (0) k (m7.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 49 (64*((161:ℤ):ZMod 49)) k (m7.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 49 (289*((161:ℤ):ZMod 49)) k (m7.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=7) (e:=2) (by decide) (by decide) m7 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.D161
