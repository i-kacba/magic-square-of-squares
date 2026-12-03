import MagicSquareResearch.MixedGenusTwo

/-! Exact rational Cantor certificates for eleven times the mixed divisor. -/
namespace MagicSquareCenter.MixedCantorLog
open Polynomial
noncomputable section

def poly {R : Type*} [Ring R] : List R → Polynomial R
  | [] => 0
  | a :: as => C a + X * poly as

def curve : ℚ[X] := poly [0,1,80,126,-16,1]

theorem curve_eval (x : ℚ) : curve.eval x = x*MixedPairHalf.D x := by
  simp only [curve, poly, MixedPairHalf.D, eval_add, eval_mul, eval_C, eval_X, eval_zero]
  ring

structure Chart where
  u : ℚ[X]
  v : ℚ[X]

def quad (a b c d : ℚ) : Chart := ⟨poly [a,b,1],poly [c,d]⟩

def seed : Chart := quad 1 (-6) (-2) 22
def branch : Chart := ⟨X,0⟩

private theorem poly_natDegree_le (l : List ℚ) : (poly l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [poly]
  | cons a rest ih =>
    cases rest with
    | nil => simp [poly]
    | cons b tail =>
      rw [poly]
      apply le_trans (natDegree_add_le _ _)
      apply max_le
      · simp
      · have hb := natDegree_mul_le_of_le natDegree_X.le ih
        simp only [List.length_cons] at hb ⊢
        exact le_trans hb (by omega)

private theorem quad_u (a b c d : ℚ) : IsMonicOfDegree (quad a b c d).u 2 := by
  convert isMonicOfDegree_add_add_two b a using 1
  apply Polynomial.funext
  intro x
  simp only [quad, poly, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero]
  ring

def Valid (A : Chart) : Prop :=
  A.u.Monic ∧ 0 < A.u.natDegree ∧ A.u.natDegree ≤ 2 ∧
  A.v.natDegree < A.u.natDegree ∧ A.u ∣ curve-A.v^2

private theorem quad_valid (a b c d : ℚ) (hd : (quad a b c d).u ∣ curve-(quad a b c d).v^2) :
    Valid (quad a b c d) := by
  refine ⟨(quad_u a b c d).monic, ?_, ?_, ?_, hd⟩
  · rw [(quad_u a b c d).natDegree_eq]; decide
  · rw [(quad_u a b c d).natDegree_eq]
  · rw [(quad_u a b c d).natDegree_eq]
    exact lt_of_le_of_lt (poly_natDegree_le [c,d]) (by change 1 < 2; decide)

def Reduction (A B out : Chart) (W : ℚ[X]) (c : ℚ) : Prop :=
  W.natDegree < (A.u*B.u).natDegree ∧ c≠0 ∧
  curve-W^2 = C c*(A.u*B.u)*out.u ∧ out.u ∣ W+out.v

def Secant (A B out : Chart) (W : ℚ[X]) (c : ℚ) (s t : ℚ[X]) : Prop :=
  Valid A ∧ Valid B ∧ Valid out ∧ s*A.u+t*B.u=1 ∧
  A.u ∣ W-A.v ∧ B.u ∣ W-B.v ∧ Reduction A B out W c

def Tangent (A out : Chart) (W : ℚ[X]) (c : ℚ) (s t : ℚ[X]) : Prop :=
  Valid A ∧ Valid out ∧ s*(C 2*A.v)+t*A.u=1 ∧
  A.u ∣ W-A.v ∧ Reduction A A out W c

private theorem quotient_valid {A B out : Chart} {W : ℚ[X]} {c : ℚ}
    (h : curve-W^2 = C c*(A.u*B.u)*out.u) (hv : out.u ∣ W+out.v) :
    out.u ∣ curve-out.v^2 := by
  rw [show curve-out.v^2 = (curve-W^2)+(W+out.v)*(W-out.v) by ring, h, mul_comm _ out.u]
  exact dvd_add (dvd_mul_right _ _) (hv.mul_right _)

macro "polynomial_identity" : tactic =>
  `(tactic| (apply Polynomial.funext; intro x; simp only
    [curve, seed, branch, quad, poly, eval_add, eval_sub, eval_mul, eval_pow,
      eval_C, eval_X, eval_zero, eval_one] at *; ring))

theorem seed_valid : Valid seed := by
  apply quad_valid
  refine ⟨poly [-4,65,-10,1], ?_⟩
  polynomial_identity

theorem branch_valid : Valid branch := by
  refine ⟨monic_X, by simp [branch], by simp [branch], by simp [branch], ?_⟩
  refine ⟨poly [1,80,126,-16,1], ?_⟩
  polynomial_identity

section CantorTrace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def plusT : Chart := quad (1) (-14) (2) (-38)

theorem step_plusT :
    Secant seed branch plusT (poly [0, 10, 2]) (1)
      (poly [1]) (poly [6, -1]) := by
  have complement : curve-(poly [0, 10, 2] : ℚ[X])^2 =
      C (1)*(seed.u*branch.u)*plusT.u := by
    simp (config := { failIfUnchanged := false }) only [plusT]
    polynomial_identity
  have value : plusT.u ∣ (poly [0, 10, 2] : ℚ[X])+plusT.v := by
    refine ⟨poly [2], ?_⟩
    simp (config := { failIfUnchanged := false }) only [plusT]
    polynomial_identity
  have valid : Valid plusT := quad_valid _ _ _ _ (quotient_valid complement value)
  refine ⟨seed_valid, branch_valid, valid, ?_, ?_, ?_, ?_, by norm_num, complement, value⟩
  · polynomial_identity
  · refine ⟨poly [2], ?_⟩
    simp (config := { failIfUnchanged := false }) only [plusT]
    polynomial_identity
  · refine ⟨poly [10, 2], ?_⟩
    simp (config := { failIfUnchanged := false }) only [plusT]
    polynomial_identity
  · rw [seed_valid.1.natDegree_mul branch_valid.1]
    simp (config := { failIfUnchanged := false }) only [seed, branch, natDegree_X, (quad_u _ _ _ _).natDegree_eq]
    exact lt_of_le_of_lt (poly_natDegree_le [0, 10, 2]) (by decide)

theorem plusT_valid : Valid plusT := step_plusT.2.2.1

def twice : Chart := quad (1/25) (-1334/25) (-28/125) (42052/125)

theorem step_twice :
    Tangent plusT twice (poly [-1/48, -157/16, -9/16, -5/48]) (-25/2304)
      (poly [-265/384, 19/384]) (poly [361/96]) := by
  have complement : curve-(poly [-1/48, -157/16, -9/16, -5/48] : ℚ[X])^2 =
      C (-25/2304)*(plusT.u*plusT.u)*twice.u := by
    simp (config := { failIfUnchanged := false }) only [plusT, twice]
    polynomial_identity
  have value : twice.u ∣ (poly [-1/48, -157/16, -9/16, -5/48] : ℚ[X])+twice.v := by
    refine ⟨poly [-1469/240, -5/48], ?_⟩
    simp (config := { failIfUnchanged := false }) only [plusT, twice]
    polynomial_identity
  have valid : Valid twice := quad_valid _ _ _ _ (quotient_valid complement value)
  refine ⟨plusT_valid, valid, ?_, ?_, ?_, by norm_num, complement, value⟩
  · simp only [plusT, twice]
    polynomial_identity
  · refine ⟨poly [-97/48, -5/48], ?_⟩
    simp (config := { failIfUnchanged := false }) only [plusT, twice]
    polynomial_identity
  · rw [plusT_valid.1.natDegree_mul plusT_valid.1]
    simp (config := { failIfUnchanged := false }) only [plusT, (quad_u _ _ _ _).natDegree_eq]
    exact lt_of_le_of_lt (poly_natDegree_le [-1/48, -157/16, -9/16, -5/48]) (by decide)

theorem twice_valid : Valid twice := step_twice.2.1

def twicePlusT : Chart := quad (25) (6) (140) (-4)

theorem step_twicePlusT :
    Secant twice branch twicePlusT (poly [0, 188/5, 28/5]) (1)
      (poly [25]) (poly [1334, -25]) := by
  have complement : curve-(poly [0, 188/5, 28/5] : ℚ[X])^2 =
      C (1)*(twice.u*branch.u)*twicePlusT.u := by
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT]
    polynomial_identity
  have value : twicePlusT.u ∣ (poly [0, 188/5, 28/5] : ℚ[X])+twicePlusT.v := by
    refine ⟨poly [28/5], ?_⟩
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT]
    polynomial_identity
  have valid : Valid twicePlusT := quad_valid _ _ _ _ (quotient_valid complement value)
  refine ⟨twice_valid, branch_valid, valid, ?_, ?_, ?_, ?_, by norm_num, complement, value⟩
  · simp only [twice, twicePlusT]
    polynomial_identity
  · refine ⟨poly [28/5], ?_⟩
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT]
    polynomial_identity
  · refine ⟨poly [188/5, 28/5], ?_⟩
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT]
    polynomial_identity
  · rw [twice_valid.1.natDegree_mul branch_valid.1]
    simp (config := { failIfUnchanged := false }) only [twice, branch, natDegree_X, (quad_u _ _ _ _).natDegree_eq]
    exact lt_of_le_of_lt (poly_natDegree_le [0, 188/5, 28/5]) (by decide)

theorem twicePlusT_valid : Valid twicePlusT := step_twicePlusT.2.2.1

def thrice : Chart := quad (9409/6561) (-2334358/59049) (11219990/1594323) (-2933024066/14348907)

theorem step_thrice :
    Secant twicePlusT plusT thrice (poly [1455/962, -29747/962, -3871/962, 243/962]) (-59049/925444)
      (poly [19/481, -5/1924]) (poly [6/481, 5/1924]) := by
  have complement : curve-(poly [1455/962, -29747/962, -3871/962, 243/962] : ℚ[X])^2 =
      C (-59049/925444)*(twicePlusT.u*plusT.u)*thrice.u := by
    simp (config := { failIfUnchanged := false }) only [plusT, twicePlusT, thrice]
    polynomial_identity
  have value : thrice.u ∣ (poly [1455/962, -29747/962, -3871/962, 243/962] : ℚ[X])+thrice.v := by
    refine ⟨poly [1393705/233766, 243/962], ?_⟩
    simp (config := { failIfUnchanged := false }) only [plusT, twicePlusT, thrice]
    polynomial_identity
  have valid : Valid thrice := quad_valid _ _ _ _ (quotient_valid complement value)
  refine ⟨twicePlusT_valid, plusT_valid, valid, ?_, ?_, ?_, ?_, by norm_num, complement, value⟩
  · simp only [plusT, twicePlusT, thrice]
    polynomial_identity
  · refine ⟨poly [-5329/962, 243/962], ?_⟩
    simp (config := { failIfUnchanged := false }) only [plusT, twicePlusT, thrice]
    polynomial_identity
  · refine ⟨poly [-469/962, 243/962], ?_⟩
    simp (config := { failIfUnchanged := false }) only [plusT, twicePlusT, thrice]
    polynomial_identity
  · rw [twicePlusT_valid.1.natDegree_mul plusT_valid.1]
    simp (config := { failIfUnchanged := false }) only [twicePlusT, plusT, (quad_u _ _ _ _).natDegree_eq]
    exact lt_of_le_of_lt (poly_natDegree_le [1455/962, -29747/962, -3871/962, 243/962]) (by decide)

theorem thrice_valid : Valid thrice := step_thrice.2.2.1

def fourPlusT : Chart := quad (10686361/172685881) (-11253459897/690743524) (-490836541615/4538530324442) (853317580480907/18154121297768)

theorem step_fourPlusT :
    Secant twice twicePlusT fourPlusT (poly [32690/623621, -20155054/623621, -2702510/623621, 131410/623621]) (-17268588100/388903151641)
      (poly [5175/1247242, 1855/2494484]) (poly [249407/6236210, -1855/2494484]) := by
  have complement : curve-(poly [32690/623621, -20155054/623621, -2702510/623621, 131410/623621] : ℚ[X])^2 =
      C (-17268588100/388903151641)*(twice.u*twicePlusT.u)*fourPlusT.u := by
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT, fourPlusT]
    polynomial_identity
  have value : fourPlusT.u ∣ (poly [32690/623621, -20155054/623621, -2702510/623621, 131410/623621] : ℚ[X])+fourPlusT.v := by
    refine ⟨poly [-14760068335/16390007122, 131410/623621], ?_⟩
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT, fourPlusT]
    polynomial_identity
  have valid : Valid fourPlusT := quad_valid _ _ _ _ (quotient_valid complement value)
  refine ⟨twice_valid, twicePlusT_valid, valid, ?_, ?_, ?_, ?_, by norm_num, complement, value⟩
  · simp only [twice, twicePlusT, fourPlusT]
    polynomial_identity
  · refine ⟨poly [21547638/3118105, 131410/623621], ?_⟩
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT, fourPlusT]
    polynomial_identity
  · refine ⟨poly [-3490970/623621, 131410/623621], ?_⟩
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT, fourPlusT]
    polynomial_identity
  · rw [twice_valid.1.natDegree_mul twicePlusT_valid.1]
    simp (config := { failIfUnchanged := false }) only [twice, twicePlusT, (quad_u _ _ _ _).natDegree_eq]
    exact lt_of_le_of_lt (poly_natDegree_le [32690/623621, -20155054/623621, -2702510/623621, 131410/623621]) (by decide)

theorem fourPlusT_valid : Valid fourPlusT := step_fourPlusT.2.2.1

def sevenPlusT : Chart := quad (883459794613904743643183805649/685630576652126785976626080529) (-3067466718185363272304826669614/685630576652126785976626080529) (5878555568694653702356138410025765648973565166/567721401184441450210344917078294977600227833) (-12761812196444128352778480112613997180925802026/567721401184441450210344917078294977600227833)

theorem step_sevenPlusT :
    Secant thrice fourPlusT sevenPlusT (poly [1788262626669465641394/14312985329296201933967, -205868255875363381189696/14312985329296201933967, 140065830131807711555320/14312985329296201933967, -5288223152364596629902/14312985329296201933967]) (-27965304109204951782910794484743895960529604/204861549036648306111669931125971791028357089)
      (poly [627626640593160325153437307479/805620019534455545133775665551, -38664188378871644460232367964/805620019534455545133775665551]) (poly [-1526211419781694537262029157800/805620019534455545133775665551, 38664188378871644460232367964/805620019534455545133775665551]) := by
  have complement : curve-(poly [1788262626669465641394/14312985329296201933967, -205868255875363381189696/14312985329296201933967, 140065830131807711555320/14312985329296201933967, -5288223152364596629902/14312985329296201933967] : ℚ[X])^2 =
      C (-27965304109204951782910794484743895960529604/204861549036648306111669931125971791028357089)*(thrice.u*fourPlusT.u)*sevenPlusT.u := by
    simp (config := { failIfUnchanged := false }) only [thrice, fourPlusT, sevenPlusT]
    polynomial_identity
  have value : sevenPlusT.u ∣ (poly [1788262626669465641394/14312985329296201933967, -205868255875363381189696/14312985329296201933967, 140065830131807711555320/14312985329296201933967, -5288223152364596629902/14312985329296201933967] : ℚ[X])+sevenPlusT.v := by
    refine ⟨poly [96387990823614757056119576355417406676/11851554412812064829575520014893358759, -5288223152364596629902/14312985329296201933967], ?_⟩
    simp (config := { failIfUnchanged := false }) only [thrice, fourPlusT, sevenPlusT]
    polynomial_identity
  have valid : Valid sevenPlusT := quad_valid _ _ _ _ (quotient_valid complement value)
  refine ⟨thrice_valid, fourPlusT_valid, valid, ?_, ?_, ?_, ?_, by norm_num, complement, value⟩
  · simp only [thrice, fourPlusT, sevenPlusT]
    polynomial_identity
  · refine ⟨poly [-16764851103104532922447252/3478055435018977069953981, -5288223152364596629902/14312985329296201933967], ?_⟩
    simp (config := { failIfUnchanged := false }) only [thrice, fourPlusT, sevenPlusT]
    polynomial_identity
  · refine ⟨poly [1416892090621274418724364573/376173880424562779228520694, -5288223152364596629902/14312985329296201933967], ?_⟩
    simp (config := { failIfUnchanged := false }) only [thrice, fourPlusT, sevenPlusT]
    polynomial_identity
  · rw [thrice_valid.1.natDegree_mul fourPlusT_valid.1]
    simp (config := { failIfUnchanged := false }) only [thrice, fourPlusT, (quad_u _ _ _ _).natDegree_eq]
    exact lt_of_le_of_lt (poly_natDegree_le [1788262626669465641394/14312985329296201933967, -205868255875363381189696/14312985329296201933967, 140065830131807711555320/14312985329296201933967, -5288223152364596629902/14312985329296201933967]) (by decide)

theorem sevenPlusT_valid : Valid sevenPlusT := step_sevenPlusT.2.2.1

def elevenConstant : ℚ := 94394047407411139277769484094911225256009455735190542020206186746411359961/22623127584868644095994946788927072339529321017492822805864874349242560094329
def elevenLinear : ℚ := -192233787493226134198069196445681687928878538801510367825896333417590990582966/22623127584868644095994946788927072339529321017492822805864874349242560094329
def elevenValueConstant : ℚ := -118116122275670121213927724514718172468680796732905318078126938699984121874718552626027933094474969267384090529590/3402741573103731642435167398806722841602548915497851232509273515820307414809461556978585645617995802902102146509517
def elevenValueLinear : ℚ := 83987308046417269978164900228728459021838678839285035808297983206790264231948931293491358255856362816780588657667986/3402741573103731642435167398806722841602548915497851232509273515820307414809461556978585645617995802902102146509517
def eleven : Chart := quad elevenConstant elevenLinear elevenValueConstant elevenValueLinear

theorem step_eleven :
    Secant sevenPlusT fourPlusT eleven (poly [59704987983434377355347872101891289585386255667209255554/3859971972974963580271950046622564367962129801696028626447, 56017506310432507066725610608770441351733700337020531853788/3859971972974963580271950046622564367962129801696028626447, -45616644965561734595918606131377475257725681748391466225692/3859971972974963580271950046622564367962129801696028626447, 3273254864677984179765654800312915329480335036664026443522/3859971972974963580271950046622564367962129801696028626447]) (-10714197409138088524725622458550905372444687460970974921239521372590868377781719952725804725225114791280475855764484/14899383632152232972091552618351082628345992941740782808760766813728997478334297864911351397289966742927697467843809)
      (poly [648643174637270251655184674609175209130166792725126087006084091772854946098803/824592868965450289137243816693695102247942400918809894175799735401193970206347, -39562019987777527043062389846873301624493668673322737235184288759893074505676/824592868965450289137243816693695102247942400918809894175799735401193970206347]) (poly [-181104307401064557585151666934790325153692820578087011231121343251579377215016/824592868965450289137243816693695102247942400918809894175799735401193970206347, 39562019987777527043062389846873301624493668673322737235184288759893074505676/824592868965450289137243816693695102247942400918809894175799735401193970206347]) := by
  have complement : curve-(poly [59704987983434377355347872101891289585386255667209255554/3859971972974963580271950046622564367962129801696028626447, 56017506310432507066725610608770441351733700337020531853788/3859971972974963580271950046622564367962129801696028626447, -45616644965561734595918606131377475257725681748391466225692/3859971972974963580271950046622564367962129801696028626447, 3273254864677984179765654800312915329480335036664026443522/3859971972974963580271950046622564367962129801696028626447] : ℚ[X])^2 =
      C (-10714197409138088524725622458550905372444687460970974921239521372590868377781719952725804725225114791280475855764484/14899383632152232972091552618351082628345992941740782808760766813728997478334297864911351397289966742927697467843809)*(sevenPlusT.u*fourPlusT.u)*eleven.u := by
    simp (config := { failIfUnchanged := false }) only [fourPlusT, sevenPlusT, eleven, elevenConstant, elevenLinear, elevenValueConstant, elevenValueLinear]
    polynomial_identity
  have value : eleven.u ∣ (poly [59704987983434377355347872101891289585386255667209255554/3859971972974963580271950046622564367962129801696028626447, 56017506310432507066725610608770441351733700337020531853788/3859971972974963580271950046622564367962129801696028626447, -45616644965561734595918606131377475257725681748391466225692/3859971972974963580271950046622564367962129801696028626447, 3273254864677984179765654800312915329480335036664026443522/3859971972974963580271950046622564367962129801696028626447] : ℚ[X])+eleven.v := by
    refine ⟨poly [-2677756529675348243012664229279964078426449325575795881924002081535741153178436661360105486798992/580577864585004267680727055951806077555883536638877158308018947995332970805460008015429599991131, 3273254864677984179765654800312915329480335036664026443522/3859971972974963580271950046622564367962129801696028626447], ?_⟩
    simp (config := { failIfUnchanged := false }) only [fourPlusT, sevenPlusT, eleven, elevenConstant, elevenLinear, elevenValueConstant, elevenValueLinear]
    polynomial_identity
  have valid : Valid eleven := quad_valid _ _ _ _ (quotient_valid complement value)
  refine ⟨sevenPlusT_valid, fourPlusT_valid, valid, ?_, ?_, ?_, ?_, by norm_num, complement, value⟩
  · simp only [fourPlusT, sevenPlusT, eleven, elevenConstant, elevenLinear, elevenValueConstant, elevenValueLinear]
    polynomial_identity
  · refine ⟨poly [-25645947982503702681986809747073712690677850563909910552870407914274321280/3196165357342106411907472424777612325688153563064828771399730698969031719, 3273254864677984179765654800312915329480335036664026443522/3859971972974963580271950046622564367962129801696028626447], ?_⟩
    simp (config := { failIfUnchanged := false }) only [fourPlusT, sevenPlusT, eleven, elevenConstant, elevenLinear, elevenValueConstant, elevenValueLinear]
    polynomial_identity
  · refine ⟨poly [202649731974160474524606237611721005924938990527214197262799293/101447783393727992816707391125334236718780695448175024360280054, 3273254864677984179765654800312915329480335036664026443522/3859971972974963580271950046622564367962129801696028626447], ?_⟩
    simp (config := { failIfUnchanged := false }) only [fourPlusT, sevenPlusT, eleven, elevenConstant, elevenLinear, elevenValueConstant, elevenValueLinear]
    polynomial_identity
  · rw [sevenPlusT_valid.1.natDegree_mul fourPlusT_valid.1]
    simp (config := { failIfUnchanged := false }) only [sevenPlusT, fourPlusT, (quad_u _ _ _ _).natDegree_eq]
    exact lt_of_le_of_lt (poly_natDegree_le [59704987983434377355347872101891289585386255667209255554/3859971972974963580271950046622564367962129801696028626447, 56017506310432507066725610608770441351733700337020531853788/3859971972974963580271950046622564367962129801696028626447, -45616644965561734595918606131377475257725681748391466225692/3859971972974963580271950046622564367962129801696028626447, 3273254864677984179765654800312915329480335036664026443522/3859971972974963580271950046622564367962129801696028626447]) (by decide)

theorem eleven_valid : Valid eleven := step_eleven.2.2.1

end CantorTrace

/-- The geometric facts about the Jacobian used by the rational polynomial
trace. The arithmetic certificates are explicit hypotheses of the two rules. -/
structure CantorInterpretation {J : Type*} [AddCommGroup J] (classOf : Chart → J) : Prop where
  branch_two : classOf branch + classOf branch = 0
  secant : ∀ {A B out W c s t}, Secant A B out W c s t → classOf out=classOf A+classOf B
  tangent : ∀ {A out W c s t}, Tangent A out W c s t → classOf out=classOf A+classOf A

theorem eleven_class {J : Type*} [AddCommGroup J] {classOf : Chart → J}
    (H : CantorInterpretation classOf) : classOf eleven=11 • classOf seed := by
  have trace : classOf eleven=11 • classOf seed+14 • classOf branch := by
    rw [H.secant step_eleven,H.secant step_sevenPlusT,H.secant step_fourPlusT,
      H.secant step_thrice,H.secant step_twicePlusT,H.tangent step_twice,H.secant step_plusT]
    abel
  have two : (2:ℕ) • classOf branch = 0 := by simpa only [two_nsmul] using H.branch_two
  rw [trace,show (14:ℕ)=2*7 by decide,mul_nsmul,two,nsmul_zero,add_zero]

#print axioms seed_valid
#print axioms branch_valid
#print axioms step_twice
#print axioms step_eleven
#print axioms eleven_class
end
end MagicSquareCenter.MixedCantorLog

