import MagicSquareResearch.EFERungeForms

/-! Reduction of a one-sided Laurent presentation at a split prime. -/
namespace ThreePrimeResidual.EFERungeBD

open EFEPhaseFibers

def inBox (l : EFERunge.Form) (n : ℕ) : Prop :=
  ∀ c ∈ l, c.2.1 ≤ n ∧ c.2.2.1 ≤ n ∧ c.2.2.2 ≤ n

def clear {R : Type*} [CommRing R] (l : EFERunge.Form) (n : ℕ)
    (A U B V C W : R) : R :=
  (l.map fun c => (c.1 : R)*A^c.2.1*B^c.2.2.1*C^c.2.2.2*
    U^(n-c.2.1)*V^(n-c.2.2.1)*W^(n-c.2.2.2)).sum

section Clear

variable {R : Type*} [CommRing R]

private theorem cleared_factor (x U : R) {n k : ℕ} (h : k ≤ n) :
    (x*U)^k*U^(n-k) = x^k*U^n := by
  rw [mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le h]

theorem cleared (l : EFERunge.Form) (n : ℕ) (hl : inBox l n)
    (x y z A U B V C W : R) (hx : x*U = A) (hy : y*V = B) (hz : z*W = C) :
    clear l n A U B V C W = EFERunge.evaluate l x y z * (U^n*V^n*W^n) := by
  induction l with
  | nil => simp [clear,EFERunge.evaluate]
  | cons c cs ih =>
      change ((c.1 : R)*A^c.2.1*B^c.2.2.1*C^c.2.2.2*U^(n-c.2.1)*V^(n-c.2.2.1)*
        W^(n-c.2.2.2) + clear cs n A U B V C W) =
        ((c.1 : R)*x^c.2.1*y^c.2.2.1*z^c.2.2.2+EFERunge.evaluate cs x y z)*(U^n*V^n*W^n)
      have h := hl c (by simp)
      rw [ih (fun u hu => hl u (by simp [hu]))]
      have e₁ : A^c.2.1*U^(n-c.2.1) = x^c.2.1*U^n := hx ▸ cleared_factor x U h.1
      have e₂ : B^c.2.2.1*V^(n-c.2.2.1) = y^c.2.2.1*V^n := hy ▸ cleared_factor y V h.2.1
      have e₃ : C^c.2.2.2*W^(n-c.2.2.2) = z^c.2.2.2*W^n := hz ▸ cleared_factor z W h.2.2
      calc
        _ = (c.1 : R)*(A^c.2.1*U^(n-c.2.1))*(B^c.2.2.1*V^(n-c.2.2.1))*
              (C^c.2.2.2*W^(n-c.2.2.2)) + EFERunge.evaluate cs x y z*(U^n*V^n*W^n) := by ring
        _ = _ := by rw [e₁,e₂,e₃]; ring

theorem map_clear {S : Type*} [CommRing S] (f : R →+* S)
    (l : EFERunge.Form) (n : ℕ) (A U B V C W : R) :
    f (clear l n A U B V C W) = clear l n (f A) (f U) (f B) (f V) (f C) (f W) := by
  induction l with
  | nil => simp [clear]
  | cons c cs ih =>
      change f (_ + clear cs n A U B V C W) = _ + clear cs n (f A) (f U) (f B) (f V) (f C) (f W)
      simp only [map_add, map_intCast, map_mul, map_pow, ih]

end Clear

/-- Reduction needs only the three actual denominators to be units. The
first variable can reduce to zero in the chosen presentation. -/
theorem reduce_value {R : Type*} [CommRing R] (f : G →+* R)
    (l : EFERunge.Form) (n : ℕ) (hl : inBox l n)
    {A U B V C W w : G} {x y z : K} {xr yr zr : R}
    (hx : x * emb U = emb A) (hy : y * emb V = emb B) (hz : z * emb W = emb C)
    (hxr : xr * f U = f A) (hyr : yr * f V = f B) (hzr : zr * f W = f C)
    (hu : IsUnit (f U)) (hv : IsUnit (f V)) (hw : IsUnit (f W))
    (h : EFERunge.evaluate l x y z = emb w) : EFERunge.evaluate l xr yr zr = f w := by
  have e : clear l n A U B V C W = w*(U^n*V^n*W^n) := by
    apply IsFractionRing.injective G K
    rw [map_clear, cleared l n hl x y z _ _ _ _ _ _ hx hy hz, h]
    simp
  have eq := congrArg f e
  rw [map_clear, cleared l n hl xr yr zr _ _ _ _ _ _ hxr hyr hzr] at eq
  simp only [map_mul,map_pow] at eq
  exact (((hu.pow n).mul (hv.pow n)).mul (hw.pow n)).mul_left_inj.mp eq

#print axioms reduce_value

end ThreePrimeResidual.EFERungeBD
