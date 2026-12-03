import MagicSquareResearch.Circle289Twist119Support

/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/
namespace MagicSquareCircle289Twist.D119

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
  if k=30 then 97518889569047 else
  if k=34 then 460998387053673 else
  if k=35 then 4432408346625 else
  if k=42 then 4432408346625 else
  if k=51 then 97518889569047 else
  if k=70 then 4432408346625 else
  if k=85 then 97518889569047 else
  if k=102 then 97518889569047 else
  if k=105 then 268451969 else
  if k=119 then 4432408346625 else
  if k=170 then 97518889569047 else
  if k=210 then 268451969 else
  if k=238 then 4432408346625 else
  if k=255 then 460998387053673 else
  if k=357 then 268451969 else
  if k=510 then 460998387053673 else
  if k=595 then 268451969 else
  if k=714 then 268451969 else
  if k=1190 then 268451969 else
  if k=1785 then 4432408346625 else
  if k=3570 then 4432408346625 else
  0

private def first7 (k : ℕ) : ℕ :=
  if k=1 then 97518891666198 else
  if k=17 then 460998389150824 else
  if k=7 then 34630270977 else
  if k=119 then 4398048624768 else
  if k=5 then 460998389150824 else
  if k=85 then 97518891666198 else
  if k=35 then 4398048624768 else
  if k=595 then 34630270977 else
  if k=3 then 460998389150824 else
  if k=51 then 97518891666198 else
  if k=21 then 4398048624768 else
  if k=357 then 34630270977 else
  if k=15 then 97518891666198 else
  if k=255 then 460998389150824 else
  if k=105 then 34630270977 else
  if k=1785 then 4398048624768 else
  if k=2 then 97518891666198 else
  if k=34 then 460998389150824 else
  if k=14 then 34630270977 else
  if k=238 then 4398048624768 else
  if k=10 then 460998389150824 else
  if k=170 then 97518891666198 else
  if k=70 then 4398048624768 else
  if k=1190 then 34630270977 else
  if k=6 then 460998389150824 else
  if k=102 then 97518891666198 else
  if k=42 then 4398048624768 else
  if k=714 then 34630270977 else
  if k=30 then 97518891666198 else
  if k=510 then 460998389150824 else
  if k=210 then 34630270977 else
  if k=3570 then 4398048624768 else
  0

private def second7 (k : ℕ) : ℕ :=
  if k=1 then 101916936080150 else
  if k=17 then 465396433564776 else
  if k=7 then 4398048608385 else
  if k=119 then 4432674701312 else
  if k=5 then 465396433564776 else
  if k=85 then 101916936080150 else
  if k=35 then 4432674701312 else
  if k=595 then 4398048608385 else
  if k=3 then 465396433564776 else
  if k=51 then 101916936080150 else
  if k=21 then 4432674701312 else
  if k=357 then 4398048608385 else
  if k=15 then 101916936080150 else
  if k=255 then 465396433564776 else
  if k=105 then 4398048608385 else
  if k=1785 then 4432674701312 else
  0

def m7 : Masks 49 := ⟨plain7,first7,second7,[0]⟩

theorem sieve7 {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (r : IntegralRow (119) k j l) : possible m7 (119) k j l=true := by
  have ck : ∀ k ∈ K, Covers 49 (0) k (m7.plain k) := by
    unfold Covers; decide +kernel
  have cj : ∀ k ∈ J, Covers 49 (0) k (m7.plain k) := by
    unfold Covers; decide +kernel
  have cl : ∀ k ∈ L, Covers 49 (0) k (m7.plain k) := by
    unfold Covers; decide +kernel
  have ca : ∀ k ∈ J, Covers 49 (64*((119:ℤ):ZMod 49)) k (m7.first k) := by
    unfold Covers; decide +kernel
  have cb : ∀ k ∈ L, Covers 49 (289*((119:ℤ):ZMod 49)) k (m7.second k) := by
    unfold Covers; decide +kernel
  apply chart_sieve (p:=7) (e:=2) (by decide) (by decide) m7 r (ck k hk) (cj j hj) (cl l hl)
    (ca j hj) (cb l hl)
  decide +kernel

end MagicSquareCircle289Twist.D119
