import MagicSquareResearch.EFERungeBDPrimeFactors
import Mathlib.NumberTheory.LucasPrimality

namespace ThreePrimeResidual.EFERungeBD

private theorem pow_even {R : Type*} [Monoid R] {a b c : R} {n k : ℕ}
    (hn : n = k*2) (hk : a^k=b) (h : b^2=c) : a^n=c := by
  rw [hn,pow_mul,hk,h]

private theorem pow_odd {R : Type*} [Monoid R] {a b c : R} {n k : ℕ}
    (hn : n = k*2+1) (hk : a^k=b) (h : b^2*a=c) : a^n=c := by
  rw [hn,pow_add,pow_mul,hk,pow_one,h]


def knownPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71, 89, 97, 107, 113, 131, 151, 167, 173, 193, 227, 233, 241, 257, 263, 313, 331, 337, 397, 401, 409, 449, 457, 461, 541, 569, 673, 691, 701, 857, 953, 1153, 1249, 1289, 1361, 1531, 1627, 1723, 1889, 1993, 2017, 2179, 2377, 2447, 2467, 2579, 3659, 3779, 4441, 5273, 5857, 6803, 7207, 7457, 8761, 9431, 9697, 11287, 11471, 13751, 14243, 15073, 17191, 17959, 19433, 20407, 24281, 25057, 28393, 30689, 34273, 38873, 40487, 44071, 49369, 50153, 54311, 58073, 70951, 76001, 97283, 110119, 144167, 148201, 149287, 262051, 291367, 339751, 344483, 398887, 498409, 1337209, 20380777, 81417209]

set_option maxRecDepth 16384 in
private theorem prime_2 : Nat.Prime 2 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_3 : Nat.Prime 3 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_5 : Nat.Prime 5 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_7 : Nat.Prime 7 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_11 : Nat.Prime 11 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_13 : Nat.Prime 13 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_17 : Nat.Prime 17 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_19 : Nat.Prime 19 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_23 : Nat.Prime 23 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_29 : Nat.Prime 29 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_31 : Nat.Prime 31 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_37 : Nat.Prime 37 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_41 : Nat.Prime 41 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_43 : Nat.Prime 43 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_47 : Nat.Prime 47 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_53 : Nat.Prime 53 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_59 : Nat.Prime 59 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_61 : Nat.Prime 61 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_71 : Nat.Prime 71 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_89 : Nat.Prime 89 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_97 : Nat.Prime 97 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_107 : Nat.Prime 107 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_113 : Nat.Prime 113 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_131 : Nat.Prime 131 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_151 : Nat.Prime 151 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_167 : Nat.Prime 167 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_173 : Nat.Prime 173 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_193 : Nat.Prime 193 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_227 : Nat.Prime 227 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_233 : Nat.Prime 233 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_241 : Nat.Prime 241 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_257 : Nat.Prime 257 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_263 : Nat.Prime 263 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_313 : Nat.Prime 313 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_331 : Nat.Prime 331 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_337 : Nat.Prime 337 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_397 : Nat.Prime 397 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_401 : Nat.Prime 401 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_409 : Nat.Prime 409 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_449 : Nat.Prime 449 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_457 : Nat.Prime 457 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_461 : Nat.Prime 461 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_541 : Nat.Prime 541 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_569 : Nat.Prime 569 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_673 : Nat.Prime 673 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_691 : Nat.Prime 691 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_701 : Nat.Prime 701 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_857 : Nat.Prime 857 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_953 : Nat.Prime 953 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1289 : Nat.Prime 1289 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1361 : Nat.Prime 1361 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1531 : Nat.Prime 1531 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1627 : Nat.Prime 1627 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1723 : Nat.Prime 1723 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1889 : Nat.Prime 1889 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1993 : Nat.Prime 1993 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_2017 : Nat.Prime 2017 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_2179 : Nat.Prime 2179 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_2377 : Nat.Prime 2377 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_2447 : Nat.Prime 2447 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_2467 : Nat.Prime 2467 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_2579 : Nat.Prime 2579 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_3659 : Nat.Prime 3659 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_3779 : Nat.Prime 3779 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_4441 : Nat.Prime 4441 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_5273 : Nat.Prime 5273 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_5857 : Nat.Prime 5857 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_6803 : Nat.Prime 6803 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_7207 : Nat.Prime 7207 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_7457 : Nat.Prime 7457 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_8761 : Nat.Prime 8761 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_9431 : Nat.Prime 9431 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_9697 : Nat.Prime 9697 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_11287 : Nat.Prime 11287 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_11471 : Nat.Prime 11471 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_13751 : Nat.Prime 13751 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_14243 : Nat.Prime 14243 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_15073 : Nat.Prime 15073 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_17191 : Nat.Prime 17191 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_17959 : Nat.Prime 17959 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_19433 : Nat.Prime 19433 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_20407 : Nat.Prime 20407 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_24281 : Nat.Prime 24281 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_25057 : Nat.Prime 25057 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_28393 : Nat.Prime 28393 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_30689 : Nat.Prime 30689 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_34273 : Nat.Prime 34273 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_38873 : Nat.Prime 38873 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_40487 : Nat.Prime 40487 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_44071 : Nat.Prime 44071 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_49369 : Nat.Prime 49369 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_50153 : Nat.Prime 50153 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_54311 : Nat.Prime 54311 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_58073 : Nat.Prime 58073 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_70951 : Nat.Prime 70951 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_76001 : Nat.Prime 76001 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_97283 : Nat.Prime 97283 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_110119 : Nat.Prime 110119 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_144167 : Nat.Prime 144167 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_148201 : Nat.Prime 148201 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_149287 : Nat.Prime 149287 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_262051 : Nat.Prime 262051 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_291367 : Nat.Prime 291367 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_339751 : Nat.Prime 339751 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_344483 : Nat.Prime 344483 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_398887 : Nat.Prime 398887 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_498409 : Nat.Prime 498409 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_1337209 : Nat.Prime 1337209 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime_20380777 : Nat.Prime 20380777 := by norm_num
set_option maxHeartbeats 800000 in
private theorem prime_81417209 : Nat.Prime 81417209 := by
  have full_pow_1 : (3:ZMod 81417209)^1 = 3 := by decide +kernel
  have full_pow_2 : (3:ZMod 81417209)^2 = 9 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=3) (c:=9) (n:=2) (k:=1)
      (by decide) full_pow_1 (by decide +kernel)
  have full_pow_4 : (3:ZMod 81417209)^4 = 81 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=9) (c:=81) (n:=4) (k:=2)
      (by decide) full_pow_2 (by decide +kernel)
  have full_pow_9 : (3:ZMod 81417209)^9 = 19683 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=81) (c:=19683) (n:=9) (k:=4)
      (by decide) full_pow_4 (by decide +kernel)
  have full_pow_19 : (3:ZMod 81417209)^19 = 22420541 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=19683) (c:=22420541) (n:=19) (k:=9)
      (by decide) full_pow_9 (by decide +kernel)
  have full_pow_38 : (3:ZMod 81417209)^38 = 63295093 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=22420541) (c:=63295093) (n:=38) (k:=19)
      (by decide) full_pow_19 (by decide +kernel)
  have full_pow_77 : (3:ZMod 81417209)^77 = 36486172 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=63295093) (c:=36486172) (n:=77) (k:=38)
      (by decide) full_pow_38 (by decide +kernel)
  have full_pow_155 : (3:ZMod 81417209)^155 = 37804548 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=36486172) (c:=37804548) (n:=155) (k:=77)
      (by decide) full_pow_77 (by decide +kernel)
  have full_pow_310 : (3:ZMod 81417209)^310 = 3623834 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=37804548) (c:=3623834) (n:=310) (k:=155)
      (by decide) full_pow_155 (by decide +kernel)
  have full_pow_621 : (3:ZMod 81417209)^621 = 33818912 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=3623834) (c:=33818912) (n:=621) (k:=310)
      (by decide) full_pow_310 (by decide +kernel)
  have full_pow_1242 : (3:ZMod 81417209)^1242 = 62616283 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=33818912) (c:=62616283) (n:=1242) (k:=621)
      (by decide) full_pow_621 (by decide +kernel)
  have full_pow_2484 : (3:ZMod 81417209)^2484 = 51570960 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=62616283) (c:=51570960) (n:=2484) (k:=1242)
      (by decide) full_pow_1242 (by decide +kernel)
  have full_pow_4969 : (3:ZMod 81417209)^4969 = 13928728 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=51570960) (c:=13928728) (n:=4969) (k:=2484)
      (by decide) full_pow_2484 (by decide +kernel)
  have full_pow_9938 : (3:ZMod 81417209)^9938 = 70703048 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=13928728) (c:=70703048) (n:=9938) (k:=4969)
      (by decide) full_pow_4969 (by decide +kernel)
  have full_pow_19877 : (3:ZMod 81417209)^19877 = 5915428 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=70703048) (c:=5915428) (n:=19877) (k:=9938)
      (by decide) full_pow_9938 (by decide +kernel)
  have full_pow_39754 : (3:ZMod 81417209)^39754 = 67584283 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=5915428) (c:=67584283) (n:=39754) (k:=19877)
      (by decide) full_pow_19877 (by decide +kernel)
  have full_pow_79508 : (3:ZMod 81417209)^79508 = 23275734 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=67584283) (c:=23275734) (n:=79508) (k:=39754)
      (by decide) full_pow_39754 (by decide +kernel)
  have full_pow_159017 : (3:ZMod 81417209)^159017 = 69131864 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=23275734) (c:=69131864) (n:=159017) (k:=79508)
      (by decide) full_pow_79508 (by decide +kernel)
  have full_pow_318035 : (3:ZMod 81417209)^318035 = 79955388 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=69131864) (c:=79955388) (n:=318035) (k:=159017)
      (by decide) full_pow_159017 (by decide +kernel)
  have full_pow_636071 : (3:ZMod 81417209)^636071 = 52288672 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=79955388) (c:=52288672) (n:=636071) (k:=318035)
      (by decide) full_pow_318035 (by decide +kernel)
  have full_pow_1272143 : (3:ZMod 81417209)^1272143 = 772502 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=52288672) (c:=772502) (n:=1272143) (k:=636071)
      (by decide) full_pow_636071 (by decide +kernel)
  have full_pow_2544287 : (3:ZMod 81417209)^2544287 = 76428520 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=772502) (c:=76428520) (n:=2544287) (k:=1272143)
      (by decide) full_pow_1272143 (by decide +kernel)
  have full_pow_5088575 : (3:ZMod 81417209)^5088575 = 7653401 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=76428520) (c:=7653401) (n:=5088575) (k:=2544287)
      (by decide) full_pow_2544287 (by decide +kernel)
  have full_pow_10177151 : (3:ZMod 81417209)^10177151 = 64243613 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=7653401) (c:=64243613) (n:=10177151) (k:=5088575)
      (by decide) full_pow_5088575 (by decide +kernel)
  have full_pow_20354302 : (3:ZMod 81417209)^20354302 = 25478478 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=64243613) (c:=25478478) (n:=20354302) (k:=10177151)
      (by decide) full_pow_10177151 (by decide +kernel)
  have full_pow_40708604 : (3:ZMod 81417209)^40708604 = 81417208 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=25478478) (c:=81417208) (n:=40708604) (k:=20354302)
      (by decide) full_pow_20354302 (by decide +kernel)
  have full_pow_81417208 : (3:ZMod 81417209)^81417208 = 1 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=81417208) (c:=1) (n:=81417208) (k:=40708604)
      (by decide) full_pow_40708604 (by decide +kernel)
  have power_2_1 : (3:ZMod 81417209)^1 = 3 := by decide +kernel
  have power_2_2 : (3:ZMod 81417209)^2 = 9 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=3) (c:=9) (n:=2) (k:=1)
      (by decide) power_2_1 (by decide +kernel)
  have power_2_4 : (3:ZMod 81417209)^4 = 81 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=9) (c:=81) (n:=4) (k:=2)
      (by decide) power_2_2 (by decide +kernel)
  have power_2_9 : (3:ZMod 81417209)^9 = 19683 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=81) (c:=19683) (n:=9) (k:=4)
      (by decide) power_2_4 (by decide +kernel)
  have power_2_19 : (3:ZMod 81417209)^19 = 22420541 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=19683) (c:=22420541) (n:=19) (k:=9)
      (by decide) power_2_9 (by decide +kernel)
  have power_2_38 : (3:ZMod 81417209)^38 = 63295093 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=22420541) (c:=63295093) (n:=38) (k:=19)
      (by decide) power_2_19 (by decide +kernel)
  have power_2_77 : (3:ZMod 81417209)^77 = 36486172 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=63295093) (c:=36486172) (n:=77) (k:=38)
      (by decide) power_2_38 (by decide +kernel)
  have power_2_155 : (3:ZMod 81417209)^155 = 37804548 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=36486172) (c:=37804548) (n:=155) (k:=77)
      (by decide) power_2_77 (by decide +kernel)
  have power_2_310 : (3:ZMod 81417209)^310 = 3623834 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=37804548) (c:=3623834) (n:=310) (k:=155)
      (by decide) power_2_155 (by decide +kernel)
  have power_2_621 : (3:ZMod 81417209)^621 = 33818912 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=3623834) (c:=33818912) (n:=621) (k:=310)
      (by decide) power_2_310 (by decide +kernel)
  have power_2_1242 : (3:ZMod 81417209)^1242 = 62616283 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=33818912) (c:=62616283) (n:=1242) (k:=621)
      (by decide) power_2_621 (by decide +kernel)
  have power_2_2484 : (3:ZMod 81417209)^2484 = 51570960 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=62616283) (c:=51570960) (n:=2484) (k:=1242)
      (by decide) power_2_1242 (by decide +kernel)
  have power_2_4969 : (3:ZMod 81417209)^4969 = 13928728 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=51570960) (c:=13928728) (n:=4969) (k:=2484)
      (by decide) power_2_2484 (by decide +kernel)
  have power_2_9938 : (3:ZMod 81417209)^9938 = 70703048 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=13928728) (c:=70703048) (n:=9938) (k:=4969)
      (by decide) power_2_4969 (by decide +kernel)
  have power_2_19877 : (3:ZMod 81417209)^19877 = 5915428 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=70703048) (c:=5915428) (n:=19877) (k:=9938)
      (by decide) power_2_9938 (by decide +kernel)
  have power_2_39754 : (3:ZMod 81417209)^39754 = 67584283 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=5915428) (c:=67584283) (n:=39754) (k:=19877)
      (by decide) power_2_19877 (by decide +kernel)
  have power_2_79508 : (3:ZMod 81417209)^79508 = 23275734 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=67584283) (c:=23275734) (n:=79508) (k:=39754)
      (by decide) power_2_39754 (by decide +kernel)
  have power_2_159017 : (3:ZMod 81417209)^159017 = 69131864 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=23275734) (c:=69131864) (n:=159017) (k:=79508)
      (by decide) power_2_79508 (by decide +kernel)
  have power_2_318035 : (3:ZMod 81417209)^318035 = 79955388 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=69131864) (c:=79955388) (n:=318035) (k:=159017)
      (by decide) power_2_159017 (by decide +kernel)
  have power_2_636071 : (3:ZMod 81417209)^636071 = 52288672 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=79955388) (c:=52288672) (n:=636071) (k:=318035)
      (by decide) power_2_318035 (by decide +kernel)
  have power_2_1272143 : (3:ZMod 81417209)^1272143 = 772502 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=52288672) (c:=772502) (n:=1272143) (k:=636071)
      (by decide) power_2_636071 (by decide +kernel)
  have power_2_2544287 : (3:ZMod 81417209)^2544287 = 76428520 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=772502) (c:=76428520) (n:=2544287) (k:=1272143)
      (by decide) power_2_1272143 (by decide +kernel)
  have power_2_5088575 : (3:ZMod 81417209)^5088575 = 7653401 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=76428520) (c:=7653401) (n:=5088575) (k:=2544287)
      (by decide) power_2_2544287 (by decide +kernel)
  have power_2_10177151 : (3:ZMod 81417209)^10177151 = 64243613 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=7653401) (c:=64243613) (n:=10177151) (k:=5088575)
      (by decide) power_2_5088575 (by decide +kernel)
  have power_2_20354302 : (3:ZMod 81417209)^20354302 = 25478478 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=64243613) (c:=25478478) (n:=20354302) (k:=10177151)
      (by decide) power_2_10177151 (by decide +kernel)
  have power_2_40708604 : (3:ZMod 81417209)^40708604 = 81417208 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=25478478) (c:=81417208) (n:=40708604) (k:=20354302)
      (by decide) power_2_20354302 (by decide +kernel)
  have not_2 : (3:ZMod 81417209)^40708604 ≠ 1 := by rw [power_2_40708604]; decide +kernel
  have power_2531_1 : (3:ZMod 81417209)^1 = 3 := by decide +kernel
  have power_2531_3 : (3:ZMod 81417209)^3 = 27 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=3) (c:=27) (n:=3) (k:=1)
      (by decide) power_2531_1 (by decide +kernel)
  have power_2531_7 : (3:ZMod 81417209)^7 = 2187 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=27) (c:=2187) (n:=7) (k:=3)
      (by decide) power_2531_3 (by decide +kernel)
  have power_2531_15 : (3:ZMod 81417209)^15 = 14348907 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=2187) (c:=14348907) (n:=15) (k:=7)
      (by decide) power_2531_7 (by decide +kernel)
  have power_2531_31 : (3:ZMod 81417209)^31 = 30444058 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=14348907) (c:=30444058) (n:=31) (k:=15)
      (by decide) power_2531_15 (by decide +kernel)
  have power_2531_62 : (3:ZMod 81417209)^62 = 24170386 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=30444058) (c:=24170386) (n:=62) (k:=31)
      (by decide) power_2531_31 (by decide +kernel)
  have power_2531_125 : (3:ZMod 81417209)^125 = 13661028 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=24170386) (c:=13661028) (n:=125) (k:=62)
      (by decide) power_2531_62 (by decide +kernel)
  have power_2531_251 : (3:ZMod 81417209)^251 = 2574431 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=13661028) (c:=2574431) (n:=251) (k:=125)
      (by decide) power_2531_125 (by decide +kernel)
  have power_2531_502 : (3:ZMod 81417209)^502 = 8492325 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=2574431) (c:=8492325) (n:=502) (k:=251)
      (by decide) power_2531_251 (by decide +kernel)
  have power_2531_1005 : (3:ZMod 81417209)^1005 = 9182603 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=8492325) (c:=9182603) (n:=1005) (k:=502)
      (by decide) power_2531_502 (by decide +kernel)
  have power_2531_2010 : (3:ZMod 81417209)^2010 = 58268714 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=9182603) (c:=58268714) (n:=2010) (k:=1005)
      (by decide) power_2531_1005 (by decide +kernel)
  have power_2531_4021 : (3:ZMod 81417209)^4021 = 14335566 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=58268714) (c:=14335566) (n:=4021) (k:=2010)
      (by decide) power_2531_2010 (by decide +kernel)
  have power_2531_8042 : (3:ZMod 81417209)^8042 = 18615096 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=14335566) (c:=18615096) (n:=8042) (k:=4021)
      (by decide) power_2531_4021 (by decide +kernel)
  have power_2531_16084 : (3:ZMod 81417209)^16084 = 61851300 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=18615096) (c:=61851300) (n:=16084) (k:=8042)
      (by decide) power_2531_8042 (by decide +kernel)
  have power_2531_32168 : (3:ZMod 81417209)^32168 = 19854564 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=61851300) (c:=19854564) (n:=32168) (k:=16084)
      (by decide) power_2531_16084 (by decide +kernel)
  have not_2531 : (3:ZMod 81417209)^32168 ≠ 1 := by rw [power_2531_32168]; decide +kernel
  have power_4021_1 : (3:ZMod 81417209)^1 = 3 := by decide +kernel
  have power_4021_2 : (3:ZMod 81417209)^2 = 9 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=3) (c:=9) (n:=2) (k:=1)
      (by decide) power_4021_1 (by decide +kernel)
  have power_4021_4 : (3:ZMod 81417209)^4 = 81 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=9) (c:=81) (n:=4) (k:=2)
      (by decide) power_4021_2 (by decide +kernel)
  have power_4021_9 : (3:ZMod 81417209)^9 = 19683 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=81) (c:=19683) (n:=9) (k:=4)
      (by decide) power_4021_4 (by decide +kernel)
  have power_4021_19 : (3:ZMod 81417209)^19 = 22420541 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=19683) (c:=22420541) (n:=19) (k:=9)
      (by decide) power_4021_9 (by decide +kernel)
  have power_4021_39 : (3:ZMod 81417209)^39 = 27050861 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=22420541) (c:=27050861) (n:=39) (k:=19)
      (by decide) power_4021_19 (by decide +kernel)
  have power_4021_79 : (3:ZMod 81417209)^79 = 2706712 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=27050861) (c:=2706712) (n:=79) (k:=39)
      (by decide) power_4021_39 (by decide +kernel)
  have power_4021_158 : (3:ZMod 81417209)^158 = 43716288 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=2706712) (c:=43716288) (n:=158) (k:=79)
      (by decide) power_4021_79 (by decide +kernel)
  have power_4021_316 : (3:ZMod 81417209)^316 = 36424298 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=43716288) (c:=36424298) (n:=316) (k:=158)
      (by decide) power_4021_158 (by decide +kernel)
  have power_4021_632 : (3:ZMod 81417209)^632 = 77731426 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=36424298) (c:=77731426) (n:=632) (k:=316)
      (by decide) power_4021_316 (by decide +kernel)
  have power_4021_1265 : (3:ZMod 81417209)^1265 = 58077346 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=77731426) (c:=58077346) (n:=1265) (k:=632)
      (by decide) power_4021_632 (by decide +kernel)
  have power_4021_2531 : (3:ZMod 81417209)^2531 = 35586135 :=
    pow_odd (a:=(3:ZMod 81417209)) (b:=58077346) (c:=35586135) (n:=2531) (k:=1265)
      (by decide) power_4021_1265 (by decide +kernel)
  have power_4021_5062 : (3:ZMod 81417209)^5062 = 46804354 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=35586135) (c:=46804354) (n:=5062) (k:=2531)
      (by decide) power_4021_2531 (by decide +kernel)
  have power_4021_10124 : (3:ZMod 81417209)^10124 = 60179729 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=46804354) (c:=60179729) (n:=10124) (k:=5062)
      (by decide) power_4021_5062 (by decide +kernel)
  have power_4021_20248 : (3:ZMod 81417209)^20248 = 61695904 :=
    pow_even (a:=(3:ZMod 81417209)) (b:=60179729) (c:=61695904) (n:=20248) (k:=10124)
      (by decide) power_4021_10124 (by decide +kernel)
  have not_4021 : (3:ZMod 81417209)^20248 ≠ 1 := by rw [power_4021_20248]; decide +kernel
  have original : (3:ZMod 81417209)^(81417209-1 : ℕ) = 1 :=
    (congrArg (fun j : ℕ => (3:ZMod 81417209)^j) (show (81417209:ℕ)-1 = 81417208 by decide)).trans full_pow_81417208
  refine lucas_primality 81417209 (3:ZMod 81417209) original ?_
  have pf : ∀ q ∈ ([2, 2, 2, 2531, 4021]:List ℕ), Nat.Prime q := by
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  intro q hq hdiv
  have hm := mem_of_prime_dvd_product hq [2, 2, 2, 2531, 4021] pf (by exact hdiv)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · intro H
    exact not_2 ((congrArg (fun j : ℕ => (3:ZMod 81417209)^j)
      (show ((81417209-1)/2:ℕ) = 40708604 by decide)).symm.trans H)
  · intro H
    exact not_2 ((congrArg (fun j : ℕ => (3:ZMod 81417209)^j)
      (show ((81417209-1)/2:ℕ) = 40708604 by decide)).symm.trans H)
  · intro H
    exact not_2 ((congrArg (fun j : ℕ => (3:ZMod 81417209)^j)
      (show ((81417209-1)/2:ℕ) = 40708604 by decide)).symm.trans H)
  · intro H
    exact not_2531 ((congrArg (fun j : ℕ => (3:ZMod 81417209)^j)
      (show ((81417209-1)/2531:ℕ) = 32168 by decide)).symm.trans H)
  · intro H
    exact not_4021 ((congrArg (fun j : ℕ => (3:ZMod 81417209)^j)
      (show ((81417209-1)/4021:ℕ) = 20248 by decide)).symm.trans H)

theorem known_prime (q : ℕ) (h : q ∈ knownPrimes) : q.Prime := by
  simp only [knownPrimes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_17
  · exact prime_19
  · exact prime_23
  · exact prime_29
  · exact prime_31
  · exact prime_37
  · exact prime_41
  · exact prime_43
  · exact prime_47
  · exact prime_53
  · exact prime_59
  · exact prime_61
  · exact prime_71
  · exact prime_89
  · exact prime_97
  · exact prime_107
  · exact prime_113
  · exact prime_131
  · exact prime_151
  · exact prime_167
  · exact prime_173
  · exact prime_193
  · exact prime_227
  · exact prime_233
  · exact prime_241
  · exact prime_257
  · exact prime_263
  · exact prime_313
  · exact prime_331
  · exact prime_337
  · exact prime_397
  · exact prime_401
  · exact prime_409
  · exact prime_449
  · exact prime_457
  · exact prime_461
  · exact prime_541
  · exact prime_569
  · exact prime_673
  · exact prime_691
  · exact prime_701
  · exact prime_857
  · exact prime_953
  · exact prime_1153
  · exact prime_1249
  · exact prime_1289
  · exact prime_1361
  · exact prime_1531
  · exact prime_1627
  · exact prime_1723
  · exact prime_1889
  · exact prime_1993
  · exact prime_2017
  · exact prime_2179
  · exact prime_2377
  · exact prime_2447
  · exact prime_2467
  · exact prime_2579
  · exact prime_3659
  · exact prime_3779
  · exact prime_4441
  · exact prime_5273
  · exact prime_5857
  · exact prime_6803
  · exact prime_7207
  · exact prime_7457
  · exact prime_8761
  · exact prime_9431
  · exact prime_9697
  · exact prime_11287
  · exact prime_11471
  · exact prime_13751
  · exact prime_14243
  · exact prime_15073
  · exact prime_17191
  · exact prime_17959
  · exact prime_19433
  · exact prime_20407
  · exact prime_24281
  · exact prime_25057
  · exact prime_28393
  · exact prime_30689
  · exact prime_34273
  · exact prime_38873
  · exact prime_40487
  · exact prime_44071
  · exact prime_49369
  · exact prime_50153
  · exact prime_54311
  · exact prime_58073
  · exact prime_70951
  · exact prime_76001
  · exact prime_97283
  · exact prime_110119
  · exact prime_144167
  · exact prime_148201
  · exact prime_149287
  · exact prime_262051
  · exact prime_291367
  · exact prime_339751
  · exact prime_344483
  · exact prime_398887
  · exact prime_498409
  · exact prime_1337209
  · exact prime_20380777
  · exact prime_81417209

end ThreePrimeResidual.EFERungeBD
