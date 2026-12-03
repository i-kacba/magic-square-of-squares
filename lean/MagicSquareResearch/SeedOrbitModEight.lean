import MagicSquareResearch.CoupledAbscissa

/-! All levels of the differential-addition ladder through the unit-abscissa seed.
The center-square test removes six of the eight residue classes of indices. -/

namespace MagicSquareCoupledAbscissa.SeedOrbit

abbrev Coord := ℤ × ℤ

def double (a b : ℤ) (p : Coord) : Coord :=
  ((b^2*p.1^2-a^2*p.2^2)^2,4*b^2*p.1*p.2*(b^2*p.1^2+a^2*p.2^2))

def addAdjacent (a b : ℤ) (p q : Coord) : Coord :=
  ((b^2*p.1*q.1-a^2*p.2*q.2)^2,b^4*(p.1*q.2-q.1*p.2)^2)

/-- The bit list is read least significant bit first by the recursion. -/
def ladder (a b : ℤ) : List Bool → Coord × Coord
  | [] => ((1,0),(1,1))
  | bit :: bits =>
    let (p,q) := ladder a b bits
    let s := addAdjacent a b p q
    if bit then (s,double a b q) else (double a b p,s)

def index : List Bool → ℕ
  | [] => 0
  | bit :: bits => if bit then 2*index bits+1 else 2*index bits

def Residue (p : Coord) (n : ℕ) : Prop :=
  (p.1 : ZMod 16)=1 ∧ (p.2 : ZMod 16)=(n:ZMod 16)^2

private theorem constants {a b : ℤ} (ha : 4 ∣ a) (hb : Odd b) :
    (a:ZMod 16)^2=0 ∧ (b:ZMod 16)^4=1 := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have f : ∀ t : ZMod 16, (2*t+1)^4=1 := by decide +kernel
  push_cast
  exact ⟨by rw [mul_pow,show (4:ZMod 16)^2=0 by decide +kernel,zero_mul], f _⟩

private theorem twice {a b : ℤ} {p : Coord} {n : ℕ} (h : Residue p n)
    (ka : (a:ZMod 16)^2=0) (kb : (b:ZMod 16)^4=1) :
    Residue (double a b p) (2*n) := by
  obtain ⟨u,v⟩ := h
  unfold Residue double
  dsimp only
  push_cast
  rw [ka,u,v]
  constructor
  · simpa [←pow_mul] using kb
  · linear_combination (4*(n:ZMod 16)^2)*kb

private theorem adjacent {a b : ℤ} {p q : Coord} {n : ℕ}
    (h : Residue p n) (j : Residue q (n+1))
    (ka : (a:ZMod 16)^2=0) (kb : (b:ZMod 16)^4=1) :
    Residue (addAdjacent a b p q) (2*n+1) := by
  obtain ⟨u,v⟩ := h
  obtain ⟨u',v'⟩ := j
  unfold Residue addAdjacent
  dsimp only
  push_cast
  push_cast at v'
  rw [ka,kb,u,u',v,v']
  constructor
  · simpa [←pow_mul] using kb
  · ring

theorem ladder_residues (a b : ℤ) (ha : 4 ∣ a) (hb : Odd b) (bits : List Bool) :
    Residue (ladder a b bits).1 (index bits) ∧ Residue (ladder a b bits).2 (index bits+1) := by
  obtain ⟨ka,kb⟩ := constants ha hb
  induction bits with
  | nil => norm_num [Residue,ladder,index]
  | cons bit bits ih =>
    have mid := adjacent ih.1 ih.2 ka kb
    cases bit
    · exact ⟨twice ih.1 ka kb,mid⟩
    · exact ⟨mid,by simpa only [ladder,index,ite_true,show 2*(index bits+1)=2*index bits+1+1 by omega] using twice ih.2 ka kb⟩

private theorem table :
    ∀ n j : ZMod 32, IsSquare (2*(1+n^2)*(2*j+1)^2) → n.val%8=1 ∨ n.val%8=7 := by
  unfold IsSquare
  decide +kernel

theorem square_center_index {a b : ℤ} (ha : 4 ∣ a) (hb : Odd b) {p : Coord} {n : ℕ}
    (rp : Residue p n) (hs : IsSquare (2*(p.1+p.2)*(a^2*p.2+b^2*p.1))) :
    n%8=1 ∨ n%8=7 := by
  have ca := (constants ha hb).1
  obtain ⟨u,v⟩ := rp
  have cong : (p.1+p.2)*(a^2*p.2+b^2*p.1) ≡ (1+(n:ℤ)^2)*b^2 [ZMOD 16] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    push_cast
    rw [u,v,ca]
    ring
  obtain ⟨k,hk⟩ := cong.dvd
  have twiceCong : 2*(p.1+p.2)*(a^2*p.2+b^2*p.1) ≡ 2*(1+(n:ℤ)^2)*b^2 [ZMOD 32] :=
    Int.modEq_iff_dvd.mpr ⟨k,by linear_combination 2*hk⟩
  have eq := (ZMod.intCast_eq_intCast_iff ..).mpr twiceCong
  have red := hs.map (Int.castRingHom (ZMod 32))
  change IsSquare ((2*(p.1+p.2)*(a^2*p.2+b^2*p.1):ℤ):ZMod 32) at red
  rw [eq] at red
  obtain ⟨j,hj⟩ := hb
  rw [hj] at red
  push_cast at red
  have h := table (n:ZMod 32) j red
  rw [ZMod.val_natCast] at h
  omega

theorem full_lift_index {a b : ℤ} (ha : 4 ∣ a) (hb : Odd b) (bits : List Bool)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b))
    (finite : (ladder a b bits).1.2 ≠ 0)
    (atPoint : x^2 = ((ladder a b bits).1.1:ℚ)/(ladder a b bits).1.2) :
    index bits%8=1 ∨ index bits%8=7 := by
  let p := (ladder a b bits).1
  have b0 : b≠0 := by obtain ⟨j,hj⟩ := hb; omega
  have bz : (b:ℚ)≠0 := by exact_mod_cast b0
  have vz : (p.2:ℚ)≠0 := by exact_mod_cast finite
  have eq : ((2*(p.1+p.2)*(a^2*p.2+b^2*p.1):ℤ):ℚ)=center x ((a:ℚ)/b)*(b*p.2:ℚ)^2 := by
    unfold center
    change x^2=(p.1:ℚ)/p.2 at atPoint
    rw [atPoint]
    push_cast
    field_simp
    ring
  apply square_center_index ha hb (ladder_residues a b ha hb bits).1
  apply Rat.isSquare_intCast_iff.mp
  rw [eq]
  exact h.2.2.2.2.2.2.1.mul (IsSquare.sq _)

#print axioms ladder_residues
#print axioms square_center_index
#print axioms full_lift_index
end MagicSquareCoupledAbscissa.SeedOrbit
