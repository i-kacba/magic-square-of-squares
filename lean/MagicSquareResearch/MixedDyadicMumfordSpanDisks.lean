import MagicSquareResearch.MixedDyadicSquareclass
/-! Reduction on the two residue disks of t=(X-1)/2. -/
namespace MagicSquareCenter.MixedDyadicMumfordSpan
open MixedDyadicDivisors MixedDyadicSquareclass Polynomial
open scoped QuadraticAlgebra
noncomputable section

def form {R : Type*} [CommRing R] (a b c t : R) := a+b*t+c*t^2
theorem map_form {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c t : R) :
    φ (form a b c t)=form (φ a) (φ b) (φ c) (φ t) := by simp [form]

/-- Divide by a coefficient of largest dyadic absolute value, including when a
rational coefficient has negative valuation. -/
theorem primitive (v : Fin 3 → Q) (h : ∃ i, v i≠0) :
    ∃ (k : Q) (w : Fin 3 → O), k≠0 ∧ (∀ i, v i=k*inc (w i)) ∧ ∃ i, red (w i)=1 := by
  obtain ⟨j,_,J⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => ‖v i‖) Finset.univ_nonempty
  have bound (i : Fin 3) := J i (Finset.mem_univ _)
  have nz : v j≠0 := by
    obtain ⟨i,I⟩ := h
    intro z
    have H := bound i
    rw [z,norm_zero] at H
    exact (norm_pos_iff.mpr I).not_ge H
  let w (i : Fin 3) : O := ⟨v i/v j,by rw [norm_div,div_le_one (norm_pos_iff.mpr nz)]; exact bound i⟩
  refine ⟨v j,w,nz,fun i => ?_,j,?_⟩
  · change v i=v j*(v i/v j); field_simp
  · have eq : w j=1 := Subtype.ext (div_self nz)
    rw [eq,map_one]

def digit (o : Bool) : ZMod 2 := if o then 0 else 1

/-- The actual distinguished root is 1+2t. In the F field t reduces to
zero and in the G field it reduces to one. -/
theorem disk {f : Factors} {o : Bool} (C : Chart f o) : ∃ t : B C.m,
    C.intMap (1+2*t)=root f o ∧ base red C.m t=algebraMap (ZMod 2) _ (digit o) := by
  obtain ⟨k,K⟩ := C.xNear
  let a : O := (if o then -48286 else -213855)+16384*k
  let b : O := if o then 2 else 8
  refine ⟨⟨a,b⟩,?_,?_⟩
  · rw [←C.intMap_z]; congr 1
    ext <;> simp [a,b,K,center,width] <;> cases o <;> norm_num <;> ring
  · ext <;> cases o <;> simp [a,b,base,digit,map_ofNat,
      show (16384:ZMod 2)=0 by decide] <;> decide

def intValue {m : O} (a b c : O) (t : B m) : B m :=
  form (algebraMap O _ a) (algebraMap O _ b) (algebraMap O _ c) t

theorem norm_reduces {m a b c : O} {d : ZMod 2} {t : B m}
    (T : base red m t=algebraMap (ZMod 2) _ d) :
    red (QuadraticAlgebra.norm (intValue a b c t))=(form (red a) (red b) (red c) d)^2 := by
  have N (w : B m) : red (QuadraticAlgebra.norm w)=QuadraticAlgebra.norm (base red m w) := by
    simp [QuadraticAlgebra.norm_def,base]
  rw [N,intValue,map_form,T,base_const,base_const,base_const,←map_form]
  exact QuadraticAlgebra.norm_algebraMap _

/-- If both reductions vanish, the primitive polynomial has reduction t(t+1).
Hensel lifts the root 1, and division gives the root 0. -/
theorem split_disks {a b c : O} (primitive : red a=1 ∨ red b=1 ∨ red c=1)
    (F : form (red a) (red b) (red c) 0=0) (G : form (red a) (red b) (red c) 1=0) :
    ∃ r s : O, red r=1 ∧ red s=0 ∧ IsUnit c ∧ b= -c*(r+s) ∧ a=c*r*s := by
  have table : ∀ a b c : ZMod 2, (a=1 ∨ b=1 ∨ c=1) → form a b c 0=0 →
      form a b c 1=0 → a=0 ∧ b=1 ∧ c=1 := by decide +kernel
  obtain ⟨A,B',C'⟩ := table _ _ _ primitive F G
  let P : O[X] := Polynomial.C a+Polynomial.C b*X+Polynomial.C c*X^2
  obtain ⟨r,R,R'⟩ := lift_one P (by simpa [P,form] using G)
    (by simp [P,derivative_mul,derivative_pow,B',C',map_ofNat]; decide)
  have U := unit_of_odd (show red c≠0 by rw [C']; decide)
  obtain ⟨iv,I⟩ := isUnit_iff_exists_inv.mp U
  let s := -b*iv-r
  have B : b= -c*(r+s) := by dsimp [s]; linear_combination -b*I
  have S : red s=0 := by
    have Z := congrArg red B
    simp only [map_neg,map_mul,map_add,B',C',R'] at Z
    exact (by decide : ∀ z : ZMod 2, 1= -1*(1+z) → z=0) _ Z
  refine ⟨r,s,R',S,U,B,?_⟩
  have H : a+b*r+c*r^2=0 := by simpa [P] using R
  linear_combination H-r*B

#print axioms disk
#print axioms split_disks
end
end MagicSquareCenter.MixedDyadicMumfordSpan
