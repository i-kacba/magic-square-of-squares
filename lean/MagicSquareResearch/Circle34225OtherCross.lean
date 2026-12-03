import MagicSquareResearch.Circle34225OtherLocalClasses

/-! Resolve the two complementary linear-factor classes on the nontrivial row. -/
namespace Circle34225Other
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Circle34225 (L)
open MagicSquareCircle289Twist (products mem_products)

def crossPlus : Form := ⟨11,8,19,-3⟩
def crossMinus : Form := ⟨11,-8,19,3⟩
def extra (k : ℕ) := [(crossPlus,k),(crossMinus,third 2563 k)] ++ forms 27727 43105 2035

theorem cross_classes {m n : ℤ} (cp : IsCoprime m n) (pos : 0<L 3 19 m n)
    (row : Row 27727 43105 2035 m n) :
    ∃ r : ℤ, crossPlus.eval m n=5126*r^2 ∨ crossMinus.eval m n=5126*r^2 := by
  obtain ⟨u,v,r,s,U,V,R,S⟩ := row.roots
  let P := crossPlus.eval m n
  let Q := crossMinus.eval m n
  have P' : P=(11*m+8*n)*(19*m-3*n) := by change (11*m+8*n)*(19*m+ -3*n)=_; ring
  have Q' : Q=(11*m-8*n)*(19*m+3*n) := by change (11*m+ -8*n)*(19*m+3*n)=_; ring
  have pos' : 0<P ∧ 0<Q := by
    rw [P',Q']; unfold L at pos
    constructor
    · nlinarith only [pos,sq_nonneg (m+n),sq_nonneg m,sq_nonneg n]
    · nlinarith only [pos,sq_nonneg (m-n),sq_nonneg m,sq_nonneg n]
  have sq : IsSquare ((2563:ℤ)*(P*Q)) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨(185*2563)*u*r,?_⟩
    rw [show P*Q=L 11 8 m n*L 19 3 m n by rw [P',Q']; unfold L; ring,U,R]
    ring
  let K : ℕ := 238*209*24
  have det (p : ℤ) (pa : p∣P) (pb : p∣Q) : p∣(K:ℤ)*m^3 ∧ p∣(K:ℤ)*n^3 := by
    obtain ⟨a,A⟩ := pa
    obtain ⟨b,B⟩ := pb
    rw [P'] at A
    rw [Q'] at B
    dsimp [K]
    exact ⟨⟨24*(238*m*a-(119*m-24*n)*(a-b)),by linear_combination 24*(238*m-(119*m-24*n))*A+24*(119*m-24*n)*B⟩,
      ⟨209*((209*m+119*n)*(a-b)-238*n*a),by linear_combination 209*((209*m+119*n)-238*n)*A-209*(209*m+119*n)*B⟩⟩
  obtain ⟨k,sk,kd,x,y,X,Y⟩ := pair_cores (d:=2563) cp (by decide +kernel) pos'.1 pos'.2 sq det
  have rep : Represented (extra k) m n := by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact ⟨x,X⟩
      · exact ⟨y,Y⟩
    · exact row_forms row f h
  have mem : k∈products [2,3,7,11,17,19,233] := mem_products (by decide +kernel)
    ((sk.dvd_pow_iff_dvd (by decide : (8:ℕ)≠0)).mp (kd.trans (by decide +kernel)))
  have table : ∀ k∈products [2,3,7,11,17,19,233],
      localPass 32 (extra k)=true → localPass 9 (extra k)=true → localPass 49 (extra k)=true →
      localPass 121 (extra k)=true → k=2 ∨ k=5126 := by decide +kernel
  rcases table k mem (local_pass cp rep (p:=2) (e:=5) (by decide) (by decide))
    (local_pass cp rep (p:=3) (e:=2) (by decide) (by decide))
    (local_pass cp rep (p:=7) (e:=2) (by decide) (by decide))
    (local_pass cp rep (p:=11) (e:=2) (by decide) (by decide)) with h|h
  · subst k; exact ⟨y,Or.inr Y⟩
  · subst k; exact ⟨x,Or.inl X⟩

end Circle34225Other
