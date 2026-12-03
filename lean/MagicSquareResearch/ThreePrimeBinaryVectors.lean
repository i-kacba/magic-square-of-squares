import MagicSquareResearch.ThreePrimeBinaryPhysical

/-! Exact orbit coverage for the four physical binary columns. -/
namespace ThreePrimeResidual.Physical.Binary
abbrev K := Fin 14

def index (v : Vector) : K :=
  let n := 9*(v 0).val+3*(v 1).val+(v 2).val
  ⟨(n-13)+(13-n),by have := (v 0).isLt; have := (v 1).isLt; have := (v 2).isLt; omega⟩

def unpack (n : K) : Vector := fun i =>
  ⟨((13+n.val)/(![9,3,1] i))%3,by omega⟩

theorem projection (v : Vector) : unpack (index v)=v ∨ unpack (index v)=fun i => complement (v i) := by
  have E : v=![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
  have h : ∀ a b c : Digit, let w : Vector := ![a,b,c]
      unpack (index w)=w ∨ unpack (index w)=fun i => complement (w i) := by decide +kernel
  simpa only [←E] using h (v 0) (v 1) (v 2)

def pairKey (a b : K) := 14*(min a b).val+(max a b).val
def signature (w : Fin 4 → K) := (pairKey (w 0) (w 1),pairKey (w 2) (w 3))

def axis (s : Fin 4) : Fin 3 → Bool :=
  ![true, decide (s.val/2=1), decide (s.val%2=1)]

def oneSide (s : Fin 4) (v : Vector) : Prop :=
  ∀ i, v i=1 ∨ v i=(if axis s i then 2 else 0)
instance (s v) : Decidable (oneSide s v) := inferInstanceAs (Decidable (∀ _i : Fin 3, _))
def compatible (s : Fin 4) (v : Vector) : Prop :=
  oneSide s v ∨ oneSide s (fun i => complement (v i))
instance (s v) : Decidable (compatible s v) := inferInstanceAs (Decidable (_ ∨ _))

end ThreePrimeResidual.Physical.Binary
