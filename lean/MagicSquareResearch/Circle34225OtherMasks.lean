import MagicSquareResearch.Circle34225OtherFactors

/-! A projective residue test for several binary quadratic forms at one primitive pair. -/
namespace Circle34225Other

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Form.eval {R : Type*} [CommRing R] (f : Form) (m n : R) : R :=
  (f.a*m+f.b*n)*(f.c*m+f.d*n)

def form (a b : ℤ) : Form := ⟨a,-b,a,b⟩

def Represented (fs : List (Form × ℕ)) (m n : ℤ) : Prop :=
  ∀ v ∈ fs, ∃ r : ℤ, v.1.eval m n=v.2*r^2

private def bitmap (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i::s => (2^f i) ||| bitmap f s

private theorem bit_at (f : ℕ → ℕ) {i : ℕ} {s : List ℕ} (h : i∈s) :
    (bitmap f s).testBit (f i)=true := by
  induction s with
  | nil => simp at h
  | cons q s ih =>
    rw [bitmap,Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl|e
    · simp
    · simp [ih e]

private def squareBits (N k : ℕ) := bitmap (fun i => k*i^2%N) (List.range N)

private def side (front : Bool) (x : ℕ) : ℕ × ℕ := if front then (x,1) else (1,x)

private def factorMask (N : ℕ) [NeZero N] (front : Bool) (f : Form) (k : ℕ) :=
  bitmap id ((List.range N).filter (fun t =>
    let v := side front t
    (squareBits N k).testBit (f.eval (v.1:ZMod N) v.2).val))

private def intersection (N : ℕ) [NeZero N] (front : Bool) : List (Form × ℕ) → ℕ
  | [] => 2^N-1
  | (f,k)::s => factorMask N front f (k%N) &&& intersection N front s

def localPass (N : ℕ) [NeZero N] (fs : List (Form × ℕ)) : Bool :=
  intersection N true fs != 0 || intersection N false fs != 0

private theorem side_ok {N : ℕ} [NeZero N] (front : Bool) (t : ZMod N) (fs : List (Form × ℕ))
    (h : ∀ v∈fs, ∃ r : ZMod N, let u:=side front t.val; v.1.eval (u.1:ZMod N) u.2=v.2*r^2) :
    (intersection N front fs).testBit t.val=true := by
  induction fs with
  | nil => simp [intersection,Nat.testBit_two_pow_sub_one,t.val_lt]
  | cons v fs ih =>
    obtain ⟨r,H⟩ := h v (by simp)
    rw [intersection,Nat.testBit_and,ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),Bool.and_true]
    apply bit_at id
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr t.val_lt,?_⟩
    change (squareBits N (v.2%N)).testBit (v.1.eval ((side front t.val).1:ZMod N) (side front t.val).2).val = true
    dsimp only at H
    rw [H]
    have vcast : (((v.2*r^2:ZMod N)).val)=(v.2%N)*r.val^2%N := by
      rw [←ZMod.val_natCast N ((v.2%N)*r.val^2)]
      simp only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,ZMod.natCast_mod]
    rw [vcast]
    exact bit_at _ (List.mem_range.mpr r.val_lt)

theorem local_pass {m n : ℤ} (cp : IsCoprime m n) {fs : List (Form × ℕ)} (h : Represented fs m n)
    {p e : ℕ} (pp : p.Prime) (ee : 0<e) [NeZero (p^e)] : localPass (p^e) fs = true := by
  let N := p^e
  let F := ZMod N
  have scale (t : F) (v) (hv : v∈fs) :
      ∃ s : F, v.1.eval ((m:F)*t) ((n:F)*t)=v.2*s^2 := by
    obtain ⟨r,R⟩ := h v hv
    have H := congrArg (fun z : ℤ => (z:F)) R
    dsimp [Form.eval,F,N] at H ⊢
    push_cast at H
    exact ⟨(r:F)*t,by linear_combination t^2*H⟩
  have unit (z : ℤ) : IsUnit (z:F) ↔ ¬p∣z.natAbs := by
    have H := ZMod.isUnit_natCast_iff_not_dvd_pow (a:=z.natAbs) pp ee
    rw [←Int.cast_natCast,Int.natCast_natAbs] at H
    rcases le_or_gt 0 z with pos|neg
    · simpa only [abs_of_nonneg pos] using H
    · simpa only [abs_of_neg neg,Int.cast_neg,IsUnit.neg_iff] using H
  have units : IsUnit (m:F) ∨ IsUnit (n:F) := by
    rw [unit,unit]; by_contra! h
    exact pp.not_dvd_one ((Int.isCoprime_iff_nat_coprime.mp cp).gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
  have inv (z : F) (hz : IsUnit z) : ∃ t : F, z*t=1 := by
    obtain ⟨v,rfl⟩ := hz
    exact ⟨↑v⁻¹,by simp⟩
  have nz {x : ℕ} {i : ℕ} (b : x.testBit i=true) : x≠0 := by rintro rfl; simp at b
  rcases units with yes|yes
  · obtain ⟨t,ht⟩ := inv m yes
    have r := side_ok (N:=N) false ((n:F)*t) fs (fun v hv => by simpa [side,ht] using scale t v hv)
    simp only [localPass,Bool.or_eq_true_iff,bne_iff_ne]; exact Or.inr (nz r)
  · obtain ⟨t,ht⟩ := inv n yes
    have r := side_ok (N:=N) true ((m:F)*t) fs (fun v hv => by simpa [side,ht] using scale t v hv)
    simp only [localPass,Bool.or_eq_true_iff,bne_iff_ne]; exact Or.inl (nz r)

def forms (d k l : ℕ) : List (Form × ℕ) :=
  [(form 11 8,k),(form 8 11,third d k),(form 19 3,l),(form 3 19,third d l)]

theorem row_forms {d k l : ℕ} {m n : ℤ} (h : Row d k l m n) : Represented (forms d k l) m n := by
  obtain ⟨u,v,r,s,U,V,R,S⟩ := h.roots
  have eq (a b : ℤ) : (form a b).eval m n=Circle34225.L a b m n := by simp [form,Form.eval,Circle34225.L]; ring
  rintro f hf
  simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨u,(eq ..).trans U⟩
  · exact ⟨v,(eq ..).trans V⟩
  · exact ⟨r,(eq ..).trans R⟩
  · exact ⟨s,(eq ..).trans S⟩

end Circle34225Other
