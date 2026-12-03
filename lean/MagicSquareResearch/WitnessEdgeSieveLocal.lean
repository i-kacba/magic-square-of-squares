import MagicSquareResearch.WitnessEdgeSieve
import Mathlib.Data.ZMod.Units

namespace MagicSquares.Witness.EdgeSieve

inductive ResidueTree (α : Type) where
  | leaf (value : α)
  | node (pivot : ℕ) (left right : ResidueTree α)

def ResidueTree.get {α : Type} (i : ℕ) : ResidueTree α → α
  | .leaf a => a
  | .node pivot left right =>
      if i < pivot then left.get i else right.get i

structure LocalTable where
  modulus : ℕ
  reps : Array ℕ
  unitCount : ℕ
  roots : ResidueTree (List ℕ)
  shapes : ResidueTree (List ℕ)
  decode : ResidueTree (ℕ × ℕ)
  bank : ℕ

def rep (s : LocalTable) (j : ℕ) : ℕ := s.reps[j]?.getD 0
def rootList (s : LocalTable) (z : ℕ) : List ℕ := s.roots.get z
def shape (s : LocalTable) (z : ℕ) : List ℕ := s.shapes.get z
def dec (s : LocalTable) (z : ℕ) : ℕ × ℕ := s.decode.get z
def code (a b c d : ℕ) : ℕ := a+8*b+64*c+512*d

def charts (s : LocalTable) : List (ℕ × ℕ) :=
  (List.range s.modulus).flatMap (fun x => [(x,1),(1,x)])

def ordinatePass (s : LocalTable) (m n : ℕ) : Bool :=
  let mm : ZMod s.modulus := m
  let nn : ZMod s.modulus := n
  (rootList s (cubic mm nn).val).any fun r =>
    let y : ZMod s.modulus := r
    !(rootList s (testA mm nn y).val).isEmpty &&
    !(rootList s (testB mm nn y).val).isEmpty &&
    !(rootList s (testC mm nn y).val).isEmpty

def choicesAt (s : LocalTable) (m n j : ℕ) (i : Fin 4) : List ℕ :=
  shape s (((rep s j : ZMod s.modulus) * factors (m : ZMod s.modulus) n i).val)

def rowCodes (s : LocalTable) (m n : ℕ) : List ℕ :=
  if ordinatePass s m n then (List.range s.unitCount).flatMap fun j =>
    (choicesAt s m n j 0).flatMap fun a =>
    (choicesAt s m n j 1).flatMap fun b =>
    (choicesAt s m n j 2).flatMap fun c =>
    (choicesAt s m n j 3).map fun d => code a b c d
  else []

def Verified (s : LocalTable) : Prop :=
  1 < s.modulus ∧
  (∀ a : Fin s.modulus, a.val ∈ rootList s (a.val^2 % s.modulus)) ∧
  (∀ j : Fin s.reps.size, ∀ a : Fin s.modulus, j.val ∈ shape s ((rep s j.val*a.val^2)%s.modulus)) ∧
  (∀ a : Fin s.modulus, (dec s a.val).1 < s.reps.size ∧
    (rep s (dec s a.val).1*(dec s a.val).2^2)%s.modulus=a.val ∧
    (a.val.Coprime s.modulus → (dec s a.val).1 < s.unitCount)) ∧
  (charts s).all (fun mn => (rowCodes s mn.1 mn.2).all s.bank.testBit) = true

instance (s : LocalTable) : Decidable (Verified s) := by unfold Verified; infer_instance

def tupleCodes (s : LocalTable) (d : Tuple) (i : Fin 4) : ℕ := (dec s (d i%s.modulus)).1

def keeps (s : LocalTable) (d : Tuple) : Bool :=
  s.bank.testBit (code (tupleCodes s d 0) (tupleCodes s d 1) (tupleCodes s d 2) (tupleCodes s d 3))

private theorem roots_sound (s : LocalTable) (hs : Verified s) [NeZero s.modulus]
    (x : ZMod s.modulus) : x.val ∈ rootList s (x^2).val := by
  have h := hs.2.1 ⟨x.val, ZMod.val_lt x⟩
  change x.val ∈ rootList s (x.val^2%s.modulus) at h
  rwa [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val] at h

private theorem ordinate_sound (s : LocalTable) (hs : Verified s) [NeZero s.modulus]
    (m n : ℕ) (y : ZMod s.modulus) (h : Residual (m : ZMod s.modulus) n y) :
    ordinatePass s m n = true := by
  obtain ⟨he, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  unfold ordinatePass
  refine List.any_eq_true.mpr ⟨y.val, ?_, ?_⟩
  · rw [← he]; exact roots_sound s hs y
  · simp only [ZMod.natCast_zmod_val, ha, hb, hc, ← pow_two a, ← pow_two b, ← pow_two c]
    have ea := List.ne_nil_of_mem (roots_sound s hs a)
    have eb := List.ne_nil_of_mem (roots_sound s hs b)
    have ec := List.ne_nil_of_mem (roots_sound s hs c)
    simp [ea, eb, ec]

private theorem shape_sound (s : LocalTable) (hs : Verified s) [NeZero s.modulus]
    {j : ℕ} (hj : j<s.reps.size) (r : ZMod s.modulus) :
    j ∈ shape s ((rep s j : ZMod s.modulus)*r^2).val := by
  have h := hs.2.2.1 ⟨j,hj⟩ ⟨r.val, ZMod.val_lt r⟩
  change j ∈ shape s ((rep s j*r.val^2)%s.modulus) at h
  rwa [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] at h

private theorem decode_sound (s : LocalTable) (hs : Verified s) [NeZero s.modulus]
    (x : ZMod s.modulus) :
    ((rep s (dec s x.val).1 : ℕ) : ZMod s.modulus)*((dec s x.val).2 : ZMod s.modulus)^2 = x := by
  have h := (hs.2.2.2.1 ⟨x.val, ZMod.val_lt x⟩).2.1
  change (rep s (dec s x.val).1*(dec s x.val).2^2)%s.modulus=x.val at h
  have he := congrArg (fun n : ℕ => (n : ZMod s.modulus)) h
  rwa [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] at he

private theorem factors_scale {R : Type} [CommRing R] (m n u : R) (i : Fin 4) :
    factors (m*u) (n*u) i = factors m n i*u := by
  fin_cases i <;> simp [factors] <;> ring

private theorem residual_scale {R : Type} [CommRing R] (m n y u : R) (h : Residual m n y) :
    Residual (m*u) (n*u) (y*u^2) := by
  obtain ⟨he, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  refine ⟨?_, ⟨a*u^2, ?_⟩, ⟨b*u^2, ?_⟩, ⟨c*u^2, ?_⟩⟩
  · unfold cubic at he ⊢; linear_combination u^4*he
  · unfold testA at ha ⊢; linear_combination u^4*ha
  · unfold testB at hb ⊢; linear_combination u^4*hb
  · unfold testC at hc ⊢; linear_combination u^4*hc

private theorem chart_of_unit (s : LocalTable) (hs : Verified s) [NeZero s.modulus]
    {m n y : ZMod s.modulus} {d : Tuple} {k : Fin 4 → ZMod s.modulus}
    (hf : ∀ i, factors m n i = (d i : ZMod s.modulus)*(k i)^2) (hr : Residual m n y)
    (hu : IsUnit m ∨ IsUnit n) : keeps s d = true := by
  obtain ⟨u, hunit, hbranch⟩ : ∃ u : ZMod s.modulus, IsUnit u ∧ (u=m ∨ u=n) := by
    rcases hu with h | h
    · exact ⟨m,h,Or.inl rfl⟩
    · exact ⟨n,h,Or.inr rfl⟩
  let z : ZMod s.modulus := ↑hunit.unit⁻¹
  have huz : u*z=1 := by
    calc
      u*z = (↑hunit.unit : ZMod s.modulus)*z := congrArg (·*z) hunit.unit_spec.symm
      _ = 1 := by simp [z]
  let uCode := (dec s u.val).1
  let lam : ZMod s.modulus := rep s uCode
  let r : ZMod s.modulus := (dec s u.val).2
  have hl : lam*r^2=u := decode_sound s hs u
  have hu' : u.val.Coprime s.modulus := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa only [ZMod.natCast_zmod_val] using hunit
  have hScale : uCode < s.unitCount := (hs.2.2.2.1 ⟨u.val,ZMod.val_lt u⟩).2.2 hu'
  let M := (m*z).val
  let N := (n*z).val
  have hm : (M : ZMod s.modulus)=m*z := ZMod.natCast_zmod_val _
  have hn : (N : ZMod s.modulus)=n*z := ZMod.natCast_zmod_val _
  have hi (i : Fin 4) : tupleCodes s d i ∈ choicesAt s M N uCode i := by
    let c := dec s ((d i)%s.modulus)
    let w : ZMod s.modulus := c.2
    have hclt : c.1 < s.reps.size := (hs.2.2.2.1 ⟨_,Nat.mod_lt _ (NeZero.pos _)⟩).1
    have hrep : ((rep s c.1 : ℕ) : ZMod s.modulus)*w^2=(d i : ZMod s.modulus) := by
      simpa only [ZMod.val_natCast] using decode_sound s hs (d i : ZMod s.modulus)
    have he : lam*factors (M : ZMod s.modulus) N i =
        (rep s c.1 : ZMod s.modulus)*(w*k i*lam*r*z)^2 := by
      rw [hm, hn, factors_scale, hf i, ← hrep]
      have hscale : lam*z = (lam*r*z)^2 := by
        calc
          lam*z = lam*z*(u*z) := by rw [huz, mul_one]
          _ = (lam*r*z)^2 := by rw [← hl]; ring
      calc
        _ = (rep s c.1 : ZMod s.modulus)*w^2*(k i)^2*(lam*z) := by ring
        _ = _ := by rw [hscale]; ring
    unfold choicesAt tupleCodes
    change c.1 ∈ shape s (lam*factors (M : ZMod s.modulus) N i).val
    rw [he]
    exact shape_sound s hs hclt _
  have hyn : Residual (M : ZMod s.modulus) N (y*z^2) := by
    rw [hm,hn]; exact residual_scale m n y z hr
  have hrow : (M,N) ∈ charts s := by
    have hvone : (1 : ZMod s.modulus).val=1 := by simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hs.1
    unfold charts
    rcases hbranch with hu | hu
    · have hM : M=1 := by dsimp [M]; rw [← hu,huz,hvone]
      exact List.mem_flatMap.mpr ⟨N, List.mem_range.mpr (ZMod.val_lt _), by simp [hM]⟩
    · have hN : N=1 := by dsimp [N]; rw [← hu,huz,hvone]
      exact List.mem_flatMap.mpr ⟨M, List.mem_range.mpr (ZMod.val_lt _), by simp [hN]⟩
  have hpass := ordinate_sound s hs M N _ hyn
  have hbank := List.all_eq_true.mp hs.2.2.2.2 _ hrow
  apply List.all_eq_true.mp hbank
  unfold rowCodes
  rw [if_pos (by simpa using hpass)]
  exact List.mem_flatMap.mpr ⟨uCode,List.mem_range.mpr hScale,
    List.mem_flatMap.mpr ⟨_,hi 0,List.mem_flatMap.mpr ⟨_,hi 1,
      List.mem_flatMap.mpr ⟨_,hi 2,List.mem_map.mpr ⟨_,hi 3,rfl⟩⟩⟩⟩⟩

theorem local_necessary (s : LocalTable) (hs : Verified s) {p e : ℕ}
    (hp : p.Prime) (he : 0<e) (hM : s.modulus=p^e) {d k : Tuple} {m y : ℤ} {n : ℕ}
    (hc : m.natAbs.Coprime n) (hf : ∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m (n : ℤ) y) : keeps s d = true := by
  let _ : NeZero s.modulus := ⟨Nat.ne_of_gt (lt_trans (by decide : 0<1) hs.1)⟩
  have hdvd : ¬p ∣ n ∨ ¬p ∣ m.natAbs := by
    by_cases hn : p ∣ n
    · right
      intro hm
      exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hm hn)
    · exact Or.inl hn
  have hunit : IsUnit (m : ZMod s.modulus) ∨ IsUnit (n : ZMod s.modulus) := by
    rw [hM]
    rcases hdvd with hn | hm
    · exact Or.inr ((ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hn)
    · left
      have ha := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hm
      have habs : IsUnit ((|m| : ℤ) : ZMod (p^e)) := by rwa [← Int.natCast_natAbs, Int.cast_natCast]
      by_cases h : 0 ≤ m
      · rwa [abs_of_nonneg h] at habs
      · rw [abs_of_neg (lt_of_not_ge h), Int.cast_neg] at habs
        simpa only [neg_neg] using habs.neg
  apply chart_of_unit s hs (m := (m : ZMod s.modulus)) (n := (n : ZMod s.modulus))
    (y := (y : ZMod s.modulus)) (k := fun i => (k i : ZMod s.modulus)) _ _ hunit
  · intro i
    have h := congrArg (fun a : ℤ => (a : ZMod s.modulus)) (hf i)
    fin_cases i <;> simpa [factors] using h
  · obtain ⟨h,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := hr
    refine ⟨?_,⟨(a : ZMod s.modulus),?_⟩,⟨(b : ZMod s.modulus),?_⟩,⟨(c : ZMod s.modulus),?_⟩⟩
    · simpa [cubic] using congrArg (fun x : ℤ => (x : ZMod s.modulus)) h
    · simpa [testA] using congrArg (fun x : ℤ => (x : ZMod s.modulus)) ha
    · simpa [testB] using congrArg (fun x : ℤ => (x : ZMod s.modulus)) hb
    · simpa [testC] using congrArg (fun x : ℤ => (x : ZMod s.modulus)) hc

#print axioms local_necessary

end MagicSquares.Witness.EdgeSieve
