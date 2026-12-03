import MagicSquareResearch.MixedDyadicSquareclassFields

/-! Integral representatives, with a square correction at the G-component of u.
All finite residues are calculated from the labeled factor coefficients. -/
namespace MagicSquareCenter.MixedDyadicSquareclass
open MixedDyadicDivisors Polynomial
open scoped QuadraticAlgebra
noncomputable section

def otherLead (own : Bool) : ℕ := if own then 855418 else 193142
def otherConst (own : Bool) : ℕ := if own then 774281 else 959929

/-- Raw numerators with common denominator 64. The last two columns are multiplied
to form the fourth global generator. -/
def raw {R : Type*} [CommRing R] (own : Bool) (z j c d : R) : Fin 9 → R :=
  ![-64*z,64*(-124-z),16*(if own then -z else 1)*(z^2+c*z+d),
    (if own then 16 else 4*(1+j)^2)*(z^2-30*z-23),-64,64*z,
    5*z^3-81*z^2+659*z+409,7*z^3-115*z^2+929*z+171,2*(-z^3+17*z^2-135*z-9)]

def rawAt {R : Type*} [CommRing R] (own : Bool) (m x k c d : R) : Fin 9 → B m :=
  raw own ⟨x,k⟩ ⟨0,1⟩ (algebraMap R _ c) (algebraMap R _ d)

theorem base_const {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m r : R) :
    base φ m (algebraMap R _ r)=algebraMap S _ (φ r) := by ext <;> simp [base]

theorem map_raw {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (own : Bool)
    (z j c d : R) (i : Fin 9) :
    φ (raw own z j c d i)=raw own (φ z) (φ j) (φ c) (φ d) i := by
  cases own <;> fin_cases i <;> simp [raw,map_ofNat]

theorem map_rawAt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (own : Bool)
    (m x k c d : R) (i : Fin 9) :
    base φ m (rawAt own m x k c d i)=rawAt own (φ m) (φ x) (φ k) (φ c) (φ d) i := by
  unfold rawAt
  rw [map_raw,base_const,base_const]
  congr 1
  ext <;> simp [base]

abbrev R512 := ZMod 512
abbrev mod512 : O →+* R512 := res 9
def sample (own top : Bool) (i : Fin 9) :=
  rawAt (R:=R512) own ((rad own: R512)+(if top then 256 else 0)) (center own)
    (width own) (otherLead own) (otherConst own) i

def residues (own : Bool) (i : Fin 9) : ZMod 8 × ZMod 8 :=
  (↑((sample own false i).re.val/64),↑((sample own false i).im.val/64))

theorem sample_residue : ∀ (own top : Bool) (i : Fin 9),
    (sample own top i).re=64*((residues own i).1.val:R512) ∧
    (sample own top i).im=64*((residues own i).2.val:R512) := by decide +kernel

variable {f : Factors} {own : Bool}

def Chart.input (C : Chart f own) (i : Fin 9) : B C.m :=
  rawAt own C.m C.x (width own) (lead f (!own)) (constTerm f (!own)) i

private theorem residue_near (n : ℕ) {x : O} (h : ∃ t:O, x=n+65536*t) : mod512 x=n := by
  obtain ⟨t,T⟩ := h
  rw [T,map_add,map_natCast,map_mul,map_ofNat,show (65536:R512)=0 by decide,zero_mul,add_zero]

private theorem const_near (n : ℕ) {x : O} (h : ∃ t:O, x=n+1048576*t) : mod512 x=n := by
  obtain ⟨t,T⟩ := h
  rw [T,map_add,map_natCast,map_mul,map_ofNat,show (1048576:R512)=0 by decide,zero_mul,add_zero]

theorem Chart.remainders (C : Chart f own) (i : Fin 9) :
    mod512 (C.input i).re=64*((residues own i).1.val:R512) ∧
    mod512 (C.input i).im=64*((residues own i).2.val:R512) := by
  obtain ⟨t,T⟩ := C.xNear
  have xEq : mod512 C.x=(center own:R512) := by
    rw [T,map_add,map_intCast,map_mul,map_ofNat,show (32768:R512)=0 by decide,zero_mul,add_zero]
  have cEq : mod512 (lead f (!own))=(otherLead own:R512) := by
    cases own
    · exact residue_near 193142 f.nearA
    · exact residue_near 855418 f.nearC
  have dEq : mod512 (constTerm f (!own))=(otherConst own:R512) := by
    cases own
    · exact const_near 959929 f.nearB
    · exact const_near 774281 f.nearD
  obtain ⟨v,V⟩ := C.mNear
  have top : ∃ b : Bool, 256*mod512 v=if b then 256 else 0 := by
    have H : ∀ y : R512, ∃ b:Bool, 256*y=if b then 256 else 0 := by decide +kernel
    exact H _
  obtain ⟨b,B'⟩ := top
  have mEq : mod512 C.m=(rad own:R512)+(if b then 256 else 0) := by
    rw [V,map_add,map_natCast,map_mul,map_ofNat,B']
  have eq := map_rawAt mod512 own C.m C.x (width own) (lead f (!own)) (constTerm f (!own)) i
  have A := congrArg QuadraticAlgebra.re eq
  have B'' := congrArg QuadraticAlgebra.im eq
  change mod512 (C.input i).re=_ at A
  change mod512 (C.input i).im=_ at B''
  simp only [xEq,cEq,dEq,map_natCast] at A B''
  let reAt (m : R512) := (rawAt own m (center own) (width own) (otherLead own) (otherConst own) i).re
  let imAt (m : R512) := (rawAt own m (center own) (width own) (otherLead own) (otherConst own) i).im
  exact ⟨A.trans ((congrArg reAt mEq).trans (sample_residue own b i).1),
    B''.trans ((congrArg imAt mEq).trans (sample_residue own b i).2)⟩

private theorem clear64 (x : O) (r : ZMod 8) (H : mod512 x=64*(r.val:R512)) :
    ∃ a : O, x=64*a ∧ mod8 a=r := by
  have eq : mod512 x=mod512 (64*(r.val:O)) := by simpa only [map_mul,map_ofNat,map_natCast] using H
  obtain ⟨t,T⟩ := res_dvd (n:=9) eq
  refine ⟨r.val+8*t,by linear_combination T,?_⟩
  rw [map_add,map_natCast,map_mul,map_ofNat,show (8:ZMod 8)=0 by decide,zero_mul,add_zero,ZMod.natCast_zmod_val]

theorem Chart.integral_reps (C : Chart f own) :
    ∃ t : Fin 9 → B C.m, ∀ i, C.input i=64*t i ∧
      mod8 (t i).re=(residues own i).1 ∧ mod8 (t i).im=(residues own i).2 := by
  have H (i : Fin 9) : ∃ u v : O, (C.input i).re=64*u ∧ (C.input i).im=64*v ∧
      mod8 u=(residues own i).1 ∧ mod8 v=(residues own i).2 := by
    obtain ⟨u,U,T⟩ := clear64 _ _ (C.remainders i).1
    obtain ⟨v,V,W⟩ := clear64 _ _ (C.remainders i).2
    exact ⟨u,v,U,V,T,W⟩
  choose u v U V T W using H
  refine ⟨fun i => ⟨u i,v i⟩,fun i => ⟨?_,T i,W i⟩⟩
  ext <;> simp <;> first | exact U i | exact V i

#print axioms Chart.integral_reps
end
end MagicSquareCenter.MixedDyadicSquareclass
