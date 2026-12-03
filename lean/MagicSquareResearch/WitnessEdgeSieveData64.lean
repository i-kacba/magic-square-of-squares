import MagicSquareResearch.WitnessEdgeSieveLocal

namespace MagicSquares.Witness.EdgeSieve

def table64 : LocalTable where
  modulus := 64
  reps := #[1, 3, 5, 7, 2, 6, 10, 14]
  unitCount := 4
  roots := (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf [0, 8, 16, 24, 32, 40, 48, 56]) (.leaf [1, 31, 33, 63])) (.leaf [])) (.node 6 (.node 5 (.leaf [2, 14, 18, 30, 34, 46, 50, 62]) (.leaf [])) (.leaf []))) (.node 12 (.node 10 (.node 9 (.leaf []) (.leaf [3, 29, 35, 61])) (.leaf [])) (.leaf []))) (.node 24 (.node 20 (.node 18 (.node 17 (.leaf [4, 12, 20, 28, 36, 44, 52, 60]) (.leaf [9, 23, 41, 55])) (.leaf [])) (.leaf [])) (.node 28 (.node 26 (.node 25 (.leaf []) (.leaf [5, 27, 37, 59])) (.leaf [])) (.leaf [])))) (.node 48 (.node 40 (.node 36 (.node 34 (.node 33 (.leaf []) (.leaf [15, 17, 47, 49])) (.leaf [])) (.node 38 (.node 37 (.leaf [6, 10, 22, 26, 38, 42, 54, 58]) (.leaf [])) (.leaf []))) (.node 44 (.node 42 (.node 41 (.leaf []) (.leaf [13, 19, 45, 51])) (.leaf [])) (.leaf []))) (.node 56 (.node 52 (.node 50 (.node 49 (.leaf []) (.leaf [7, 25, 39, 57])) (.leaf [])) (.leaf [])) (.node 60 (.node 58 (.node 57 (.leaf []) (.leaf [11, 21, 43, 53])) (.leaf [])) (.leaf [])))))
  shapes := (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf [0, 1, 2, 3, 4, 5, 6, 7]) (.leaf [0])) (.node 3 (.leaf [4]) (.leaf [1]))) (.node 6 (.node 5 (.leaf [0]) (.leaf [2])) (.node 7 (.leaf [5]) (.leaf [3])))) (.node 12 (.node 10 (.node 9 (.leaf [4]) (.leaf [0])) (.node 11 (.leaf [6]) (.leaf [1]))) (.node 14 (.node 13 (.leaf [1]) (.leaf [2])) (.node 15 (.leaf [7]) (.leaf [3]))))) (.node 24 (.node 20 (.node 18 (.node 17 (.leaf [0, 2]) (.leaf [0])) (.node 19 (.leaf [4]) (.leaf [1]))) (.node 22 (.leaf [2]) (.node 23 (.leaf [5]) (.leaf [3])))) (.node 28 (.node 26 (.node 25 (.leaf [5]) (.leaf [0])) (.node 27 (.leaf [6]) (.leaf [1]))) (.node 30 (.node 29 (.leaf [3]) (.leaf [2])) (.node 31 (.leaf [7]) (.leaf [3])))))) (.node 48 (.node 40 (.node 36 (.node 34 (.node 33 (.leaf [4, 5, 6, 7]) (.leaf [0])) (.node 35 (.leaf [4]) (.leaf [1]))) (.node 38 (.node 37 (.leaf [0]) (.leaf [2])) (.node 39 (.leaf [5]) (.leaf [3])))) (.node 44 (.node 42 (.node 41 (.leaf [6]) (.leaf [0])) (.node 43 (.leaf [6]) (.leaf [1]))) (.node 46 (.node 45 (.leaf [1]) (.leaf [2])) (.node 47 (.leaf [7]) (.leaf [3]))))) (.node 56 (.node 52 (.node 50 (.node 49 (.leaf [1, 3]) (.leaf [0])) (.node 51 (.leaf [4]) (.leaf [1]))) (.node 54 (.leaf [2]) (.node 55 (.leaf [5]) (.leaf [3])))) (.node 60 (.node 58 (.node 57 (.leaf [7]) (.leaf [0])) (.node 59 (.leaf [6]) (.leaf [1]))) (.node 62 (.node 61 (.leaf [3]) (.leaf [2])) (.node 63 (.leaf [7]) (.leaf [3])))))))
  decode := (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (0, 0)) (.leaf (0, 1))) (.node 3 (.leaf (4, 1)) (.leaf (1, 1)))) (.node 6 (.node 5 (.leaf (0, 2)) (.leaf (2, 1))) (.node 7 (.leaf (5, 1)) (.leaf (3, 1))))) (.node 12 (.node 10 (.node 9 (.leaf (4, 2)) (.leaf (0, 3))) (.node 11 (.leaf (6, 1)) (.leaf (1, 5)))) (.node 14 (.node 13 (.leaf (1, 2)) (.leaf (2, 13))) (.node 15 (.leaf (7, 1)) (.leaf (3, 11)))))) (.node 24 (.node 20 (.node 18 (.node 17 (.leaf (0, 4)) (.leaf (0, 9))) (.node 19 (.leaf (4, 3)) (.leaf (1, 7)))) (.node 22 (.node 21 (.leaf (2, 2)) (.leaf (2, 9))) (.node 23 (.leaf (5, 5)) (.leaf (3, 7))))) (.node 28 (.node 26 (.node 25 (.leaf (5, 2)) (.leaf (0, 5))) (.node 27 (.leaf (6, 3)) (.leaf (1, 3)))) (.node 30 (.node 29 (.leaf (3, 2)) (.leaf (2, 11))) (.node 31 (.leaf (7, 5)) (.leaf (3, 13))))))) (.node 48 (.node 40 (.node 36 (.node 34 (.node 33 (.leaf (4, 4)) (.leaf (0, 15))) (.node 35 (.leaf (4, 7)) (.leaf (1, 15)))) (.node 38 (.node 37 (.leaf (0, 6)) (.leaf (2, 15))) (.node 39 (.leaf (5, 7)) (.leaf (3, 15))))) (.node 44 (.node 42 (.node 41 (.leaf (6, 2)) (.leaf (0, 13))) (.node 43 (.leaf (6, 7)) (.leaf (1, 11)))) (.node 46 (.node 45 (.leaf (1, 6)) (.leaf (2, 3))) (.node 47 (.leaf (7, 7)) (.leaf (3, 5)))))) (.node 56 (.node 52 (.node 50 (.node 49 (.leaf (1, 4)) (.leaf (0, 7))) (.node 51 (.leaf (4, 5)) (.leaf (1, 9)))) (.node 54 (.node 53 (.leaf (2, 6)) (.leaf (2, 7))) (.node 55 (.leaf (5, 3)) (.leaf (3, 9))))) (.node 60 (.node 58 (.node 57 (.leaf (7, 2)) (.leaf (0, 11))) (.node 59 (.leaf (6, 5)) (.leaf (1, 13)))) (.node 62 (.node 61 (.leaf (3, 6)) (.leaf (2, 5))) (.node 63 (.leaf (7, 3)) (.leaf (3, 3))))))))
  bank := 1394544716169175312574179465139387498197475911012933139488397995351510102072973002769282710693794603816898711784861786263015216066492852559778694164854246421145559136996923391750539450312114299468168922739467930116209237724980630555576222924271192307786491456201804288948455428899137430528304155981340813435823495211282580661946430454610816809013569162519171846390323529306107596407979379224529030858674231397838384916159398705622457048261385706023192791650913833485909708535410127949685302028375584560764971958969907151431047181268375662303083253681173113639150515336603778305965266874214543232971384737518691471311149700405734151556162239000653483961776735018656501198125665091703405871332815078185790694066434111398084010002322575980711944247514383740135653318645908050939029081352954809592849797850463024577305603953512318800396191093161623378899329026863725671931267455705171820381473003384456992024298008411644222395302759091227344569178994785010125277255046037370230366762495121719430970179436362688949255238749774289471730069975758293137210167676536417549769829784823094207616331555480623507721108938223748808829197791236317912142012482760

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem verify64 : Verified table64 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem necessary64 {d k : Tuple} {m y : ℤ} {n : ℕ}
    (hc : m.natAbs.Coprime n) (hf : ∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m (n : ℤ) y) : keeps table64 d = true :=
  local_necessary table64 verify64 (p := 2) (e := 6)
    (by decide) (by decide) rfl hc hf hr

#print axioms necessary64

end MagicSquares.Witness.EdgeSieve
