import MagicSquareResearch.FourPrimeAllUnitElimination

/-! No fourth prime can complete the three fixed rows of norms 41,73,89
in an all-unit square. The same two edge equations are checked for every
injective selection and every choice of physical projection signs. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
open MagicSquareCenter

def fixed (i : Fin 3) : G := ![(⟨5,4⟩:G),⟨8,3⟩,⟨8,5⟩] i
def fixedNorm : Fin 3 → ℕ := ![41,73,89]

/-- Two generators of the same prime norm differ by a unit and possibly
conjugation. Fourth powers absorb the unit. -/
private theorem fourth_choice {p : ℕ} (prime : p.Prime) {u v : G} (U : normZ u=p) (V : normZ v=p) :
    ∃ b, u^4=side b (v^4) := by
  have natNorm {z : G} (N : normZ z=p) : z.norm.natAbs=p := by
    rw [←normZ_eq,N,Int.natAbs_natCast]
  obtain ⟨i,hi,w,N,h⟩ := MagicSquares.Witness.gaussian_prime_block (z:=u) (π:=v) (n:=1) (q:=1)
    prime (natNorm V) prime.not_dvd_one (by simpa using natNorm U)
  have w4 : w^4=1 := by
    have wn : normZ w=1 := by rw [normZ_eq,←GaussianInt.abs_natCast_norm,N]; rfl
    obtain ⟨r,t⟩ := w
    change r^2+t^2=1 at wn
    have rb : -1≤r ∧ r≤1 := by constructor <;> nlinarith [sq_nonneg t]
    have tb : -1≤t ∧ t≤1 := by constructor <;> nlinarith [sq_nonneg r]
    obtain ⟨rl,ru⟩ := rb; obtain ⟨tl,tu⟩ := tb
    interval_cases r <;> interval_cases t <;> first | decide | norm_num at wn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
  · exact ⟨false,by simp [h,side,mul_pow,w4,star_pow]⟩
  · exact ⟨true,by simp [h,side,mul_pow,w4]⟩

private def flipKey (b : Fin 3 → Bool) (k : Fin 8) :=
  pack (!(bits k 1 ^^ b 0)) (!(bits k 2 ^^ b 1)) (!(bits k 3 ^^ b 2))

private theorem flipKey_injective : ∀ b : Fin 3 → Bool, Function.Injective (flipKey b) := by
  unfold Function.Injective; decide +kernel

private def R (k : Fin 8) := residual (fixed 0) (fixed 1) (fixed 2) k

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem modular_table : ∀ a b c d : Fin 8,
    a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → ∀ i j k l : Bool,
    area (signedG k (R c)-signedG i (R a)-signedG j (R b))
         (signedG l (R d)-signedG i (R a)+signedG j (R b))%257≠0 := by
  intro a
  fin_cases a <;> decide +kernel

/-- Congruence of both Gaussian coordinates. -/
def Residues (m : ℕ) (u v : G) : Prop :=
  (u.re:ZMod m)=v.re ∧ (u.im:ZMod m)=v.im

private theorem residue_mul {m u v x y} (h : Residues m u v) (g : Residues m x y) :
    Residues m (u*x) (v*y) := by
  constructor <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,h.1,h.2,g.1,g.2]

private theorem residue_side {m u v} (h : Residues m u v) (b : Bool) :
    Residues m (side b u) (side b v) := by
  cases b
  · exact ⟨h.1,by simpa [side,Zsqrtd.im_star] using congrArg Neg.neg h.2⟩
  · exact h

private theorem residue_signed {m u v} (h : Residues m u v) (b : Bool) :
    Residues m (signedG b u) (signedG b v) := by
  cases b
  · exact ⟨by simpa [signedG] using congrArg Neg.neg h.1,by simpa [signedG] using congrArg Neg.neg h.2⟩
  · exact h

/-- A residue tube in the three moving Gaussian factors excludes all five
classes for an arbitrary fourth factor. The three orientation choices are
made once, independently of the physical column. -/
theorem excluded_residues {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (pure : ∀ j i, M j i≠1)
    (localData : ∀ i : Fin 3, ∃ b, Residues 257 ((a i.castSucc)^4) (side b ((fixed i)^4))) : False := by
  choose b hb using localData
  obtain ⟨k,s,inj,h⟩ := three_factor_equation H A S distinct pure
  let l := flipKey b ∘ k
  let F j := signedG (s j) (residual (a 0) (a 1) (a 2) (k j))
  let V j := signedG (s j) (R (l j))
  change area (F 2-F 0-F 1) (F 3-F 0+F 1)=0 at h
  have E : ∀ a b c, bits (pack a b c)=![false,a,b,c] := by decide
  have comp (d e : Bool) (z : G) : side d (side e z)=side (!(d ^^ e)) z := by
    cases d <;> cases e <;> simp [side]
  have congr (j) : Residues 257 (F j) (V j) := by
    apply residue_signed
    have X := residue_mul (residue_mul (residue_side (hb 0) (bits (k j) 1))
      (residue_side (hb 1) (bits (k j) 2))) (residue_side (hb 2) (bits (k j) 3))
    simp only [R,residual,l,Function.comp_apply,flipKey,E]
    simp only [comp] at X
    exact X
  have modArea : (area (F 2-F 0-F 1) (F 3-F 0+F 1):ZMod 257) =
      (area (V 2-V 0-V 1) (V 3-V 0+V 1):ZMod 257) := by
    simp only [area,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,
      Int.cast_sub,Int.cast_add,Int.cast_mul,(congr _).1,(congr _).2]
  rw [h,Int.cast_zero] at modArea
  have zero := (ZMod.intCast_eq_intCast_iff' (area (V 2-V 0-V 1) (V 3-V 0+V 1)) 0 257).mp modArea.symm
  have L := (flipKey_injective b).comp inj
  exact modular_table (l 0) (l 1) (l 2) (l 3) (L.ne (by decide)) (L.ne (by decide)) (L.ne (by decide))
    (L.ne (by decide)) (L.ne (by decide)) (L.ne (by decide)) (s 0) (s 1) (s 2) (s 3) zero

theorem fixed_three {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (pure : ∀ j i, M j i≠1)
    (p0 : p 0=41) (p1 : p 1=73) (p2 : p 2=89) : False := by
  apply excluded_residues H A S distinct pure
  intro i
  have N : normZ (a i.castSucc)=fixedNorm i := by
    rw [A.norm,Nat.cast_inj]
    fin_cases i <;> assumption
  have V : normZ (fixed i)=fixedNorm i := (by decide : ∀ i, normZ (fixed i)=fixedNorm i) i
  have P : (fixedNorm i).Prime := (by decide : ∀ i, (fixedNorm i).Prime) i
  obtain ⟨b,hb⟩ := fourth_choice P N V
  exact ⟨b,hb ▸ ⟨rfl,rfl⟩⟩

/-- It suffices to exhibit one Gaussian generator for each of the three
prime norms with the given coordinate residues. This hypothesis depends
only on the prime data and can be verified before a board is supplied. -/
theorem square_exception_of_residues {g : Fin 3 → Fin 3 → ℤ} {t : ℤ} (lines : Lines g t)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 4 → ℕ} (center : g 1 1=(e:ℤ)^2) (H : Support e p)
    (specified : ∀ i : Fin 3, ∃ v : G, normZ v=p i.castSucc ∧ Residues 257 (v^4) ((fixed i)^4)) :
    ∃ j, ¬(directions (g 0 0-g 1 1) (g 0 2-g 1 1) j).natAbs.Coprime e := by
  by_contra! units
  obtain ⟨a,M,A,S,_⟩ := square_signature lines prim distinct sq center H
  have board := ((lines_iff g t).mp lines).2.trans
    (congrArg (fun m => grid m (g 0 0-g 1 1) (g 0 2-g 1 1)) center)
  apply excluded_residues H A S (board ▸ distinct) ((all_unit_iff H A S).mpr units)
  intro i
  obtain ⟨v,N,C⟩ := specified i
  obtain ⟨b,hb⟩ := fourth_choice (H.prime _) (A.norm _) N
  exact ⟨b,hb ▸ residue_side C b⟩

/-- On any original square with this center, at least one of the four
offsets shares a prime with the center root, for every fourth prime. -/
theorem square_forces_exception {g : Fin 3 → Fin 3 → ℤ} {t : ℤ} (lines : Lines g t)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {s : ℕ} (hs : s.Prime) (ha : 41≠s) (hb : 73≠s) (hc : 89≠s)
    (center : g 1 1=((41*73*89*s:ℕ):ℤ)^2) :
    ∃ j, ¬(directions (g 0 0-g 1 1) (g 0 2-g 1 1) j).natAbs.Coprime (41*73*89*s) := by
  by_contra! allUnit
  have H := support_four (p:=41) (q:=73) (r:=89) (s:=s)
    (by decide) (by decide) (by decide) hs (by decide) (by decide) ha (by decide) hb hc
  obtain ⟨a,M,A,S,nec⟩ := square_signature lines prim distinct sq center H
  have board := ((lines_iff g t).mp lines).2.trans
    (congrArg (fun m => grid m (g 0 0-g 1 1) (g 0 2-g 1 1)) center)
  exact fixed_three H A S (board ▸ distinct) ((all_unit_iff H A S).mpr allUnit) rfl rfl rfl

set_option maxRecDepth 8192 in
/-- A second triple of prime norms in the same congruence family. -/
theorem shifted_generators : ∀ i : Fin 3,
    let q := (![269377,267353,664177] : Fin 3 → ℕ) i
    let v := (![(⟨519,4⟩:G),⟨8,517⟩,⟨-249,776⟩] : Fin 3 → G) i
    q.Prime ∧ normZ v=q ∧ Residues 257 (v^4) ((fixed i)^4) := by
  intro i
  unfold Residues
  fin_cases i
  · exact ⟨(by norm_num : Nat.Prime 269377), by decide +kernel⟩
  · exact ⟨(by norm_num : Nat.Prime 267353), by decide +kernel⟩
  · exact ⟨(by norm_num : Nat.Prime 664177), by decide +kernel⟩

#print axioms shifted_generators
#print axioms excluded_residues
#print axioms square_exception_of_residues
#print axioms fixed_three
#print axioms square_forces_exception
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
