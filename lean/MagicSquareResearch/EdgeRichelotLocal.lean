import MagicSquareResearch.EdgeRichelot

/-! Local Kummer generators and the finite signed squareclass sieve for model 03. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeRichelot

private def strip (p : ℕ) (n : ℤ) : ℕ → ℕ × ℤ
  | 0 => (0,n)
  | fuel+1 =>
      if n % (p : ℤ) = 0 then
        let tail := strip p (n / (p : ℤ)) fuel
        (tail.1 + 1, tail.2)
      else (0,n)

private def decompose (p : ℕ) (n : ℤ) : ℕ × ℤ := strip p n 32

private def normalized (p : ℕ) (n : ℤ) : Bool :=
  let (e,u) := decompose p n
  n == (p : ℤ)^e*u && u % (p : ℤ) != 0

/-- At odd primes the bits record valuation parity and the nonsquare unit bit.
At 2 they record valuation parity and the exponents of -1 and 5 in the odd unit. -/
private def feature (p : ℕ) (n : ℤ) : ℕ :=
  let (e,u) := decompose p n
  if p == 2 then
    let r := (u % 8).toNat
    e % 2 + (if r % 4 == 3 then 2 else 0) + (if r == 3 || r == 5 then 4 else 0)
  else
    let r := (u % (p : ℤ)).toNat
    e % 2 + (if r^((p-1)/2) % p == 1 then 0 else 2)

private def width (p : ℕ) : ℕ := if p == 2 then 8 else 4

private def pairCode (p : ℕ) (n m : ℤ) : ℕ := feature p n + width p * feature p m

private def primes : List ℕ := [2,3,5,7,11,17]

private def constants (dual : Bool) : ℤ × ℤ :=
  if dual then (-267036,-25399836) else (66759,6349959)

private def abscissae (dual : Bool) (p : ℕ) : List ℤ :=
  match dual, p with
  | false, 2 => [1,-3,-5]
  | true, 2 => [1]
  | true, 3 => [-3]
  | false, 5 => [1,6]
  | true, 5 => [1,4]
  | false, 11 => [11]
  | _, _ => []

private def hasLocalOrdinate (p : ℕ) (a b x : ℤ) : Bool :=
  let f := x^2+a
  let g := x^2+b
  normalized p x && normalized p f && normalized p g &&
    ((feature p x ^^^ feature p f) ^^^ feature p g) == 0

private def span (generators : List ℕ) : List ℕ :=
  generators.foldl
    (fun words v => (words ++ words.map (fun w => w ^^^ v)).eraseDups) [0]

private def localSpan (dual : Bool) (p : ℕ) : List ℕ :=
  let (a,b) := constants dual
  span (pairCode p a a :: pairCode p b 1 ::
    (abscissae dual p).map (fun x => pairCode p x (x^2+a)))

private def certificate (dual : Bool) (p : ℕ) : Bool :=
  let (a,b) := constants dual
  normalized p a && normalized p b && (abscissae dual p).all (hasLocalOrdinate p a b)

/-- Affine generators have local ordinates, and the two generated sizes
saturate the index product at every listed prime. -/
theorem local_spans :
    primes.all (certificate false) = true ∧ primes.all (certificate true) = true ∧
    primes.map (fun p => (localSpan false p).length) = [32,4,4,4,4,4] ∧
    primes.map (fun p => (localSpan true p).length) = [2,4,4,4,4,4] := by
  decide +kernel

private def sUnit (m : ℕ) : ℤ :=
  let basis : List ℤ := [-1,2,3,5,7,11,17]
  (basis.zipIdx.map (fun (q,j) => if m.testBit j then q else 1)).prod

/-- All signed squarefree representatives supported at the six primes. -/
private def classTable : List (ℕ × List ℕ) :=
  (List.range 128).map (fun m => (m, primes.map (fun p => feature p (sUnit m))))

theorem sUnit_normalizations :
    (List.range 128).all (fun m => primes.all (fun p => normalized p (sUnit m))) = true := by
  decide +kernel

private def candidateCodes (dual : Bool) : List (ℕ × ℕ) :=
  let rows := primes.map (fun p => (width p, localSpan dual p))
  -- Positivity at the real place for the original curve.
  let classes := classTable.filter (fun (m,_) => dual || !m.testBit 0)
  let first := classes.filter (fun (_,cs) =>
    (rows.zip cs).all (fun ((w,im),c) => im.any (fun n => n % w == c)))
  let second := classes.filter (fun (_,ds) =>
    (rows.zip ds).all (fun ((w,im),d) => im.any (fun n => n / w == d)))
  first.flatMap (fun (m,cs) =>
    second.filterMap (fun (n,ds) =>
      if (rows.zip (cs.zip ds)).all (fun ((w,im),(c,d)) => im.contains (c+w*d)) then
        some (m,n)
      else none))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
theorem global_class_codes :
    candidateCodes false =
      [(0,0),(0,26),(20,12),(20,22),(32,34),(32,56),(52,46),(52,52),
       (68,12),(68,22),(80,0),(80,26),(100,46),(100,52),(112,34),(112,56)] ∧
    candidateCodes true =
      [(0,0),(0,25),(53,44),(53,53),(81,0),(81,25),(100,44),(100,53)] := by
  decide +kernel

/-- Local composition index, allowing extra rational 2-torsion over the
local field. The relative index is that of the intersection in the dual kernel. -/
theorem local_index_identity {G G' : Type*} [CommGroup G] [CommGroup G']
    (φ : G →* G') (ψ : G' →* G) :
    φ.range.index * ψ.range.index =
      (φ.range ⊓ ψ.ker).relIndex ψ.ker * (ψ.comp φ).range.index := by
  have hr : φ.range.relIndex (φ.range ⊔ ψ.ker) =
      (φ.range ⊓ ψ.ker).relIndex ψ.ker := by
    rw [Subgroup.relIndex_sup_left, Subgroup.inf_relIndex_right]
  have hi := Subgroup.relIndex_mul_index (show φ.range ≤ φ.range ⊔ ψ.ker from le_sup_left)
  rw [hr] at hi
  rw [← MonoidHom.map_range, Subgroup.index_map, ← hi, mul_assoc]

theorem dyadic_root_arithmetic :
    (66759 : ℕ) % 8 = 7 ∧ (6349959 : ℕ) % 8 = 7 ∧
    6283200 = 2^6*98175 ∧ (98175 : ℕ) % 2 = 1 := by
  decide +kernel

/-- Equal lower and upper image bounds then give the exact rank. -/
theorem rank_eq_three {r i j : ℕ}
    (hi : 16 ≤ i ∧ i ≤ 16) (hj : 8 ≤ j ∧ j ≤ 8) (h : i*j = 16*2^r) :
    r = 3 := by
  have h₁ : i = 16 := by omega
  have h₂ : j = 8 := by omega
  rw [h₁, h₂] at h
  have hp : 2^r = (2 : ℕ)^3 := by omega
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hp

#print axioms local_spans
#print axioms sUnit_normalizations
#print axioms global_class_codes
#print axioms local_index_identity
#print axioms dyadic_root_arithmetic
#print axioms rank_eq_three

end MagicSquares.Witness.EdgeSieve.EdgeRichelot
