import MagicSquareResearch.Center

/-! Classify two patterns of four distinct entries in the nine projected lattice points. -/
namespace MagicSquareCenter.FourCell

def values (a b : ℤ) : List ℤ := [-a-b,-a,-a+b,-b,0,b,a-b,a,a+b]

/-- The three consecutive gaps are s, k*s, s with s positive. -/
def Run (k a b : ℤ) : Prop :=
  ∃ x ∈ values a b, ∃ y ∈ values a b, x<y ∧
    y+k*(y-x) ∈ values a b ∧ y+(k+1)*(y-x) ∈ values a b

def Listed (k a b : ℤ) : Prop :=
  a=b ∨ 3*a=4*b ∨ 2*a=3*b ∨ a=2*b ∨ a=3*b ∨ a=4*b ∨ (k=2 ∧ a=6*b)

private theorem coefficients {a b x : ℤ} (h : x ∈ values a b) :
    ∃ i j : ℤ, -1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1 ∧ x=i*a+j*b := by
  simp [values] at h
  rcases h with h|h|h|h|h|h|h|h|h
  all_goals subst x
  · exact ⟨-1,-1,by decide,by decide,by decide,by decide,by ring⟩
  · exact ⟨-1,0,by decide,by decide,by decide,by decide,by ring⟩
  · exact ⟨-1,1,by decide,by decide,by decide,by decide,by ring⟩
  · exact ⟨0,-1,by decide,by decide,by decide,by decide,by ring⟩
  · exact ⟨0,0,by decide,by decide,by decide,by decide,by ring⟩
  · exact ⟨0,1,by decide,by decide,by decide,by decide,by ring⟩
  · exact ⟨1,-1,by decide,by decide,by decide,by decide,by ring⟩
  · exact ⟨1,0,by decide,by decide,by decide,by decide,by ring⟩
  · exact ⟨1,1,by decide,by decide,by decide,by decide,by ring⟩

private theorem scale_values (a b t : ℤ) :
    values (t*a) (t*b) = (values a b).map (t*·) := by
  simp [values,mul_sub,mul_add]

private theorem run_scale {k a b t : ℤ} (ht : 0<t) :
    Run k (t*a) (t*b) ↔ Run k a b := by
  have mem (z : ℤ) : t*z ∈ values (t*a) (t*b) ↔ z ∈ values a b := by
    rw [scale_values,List.mem_map]
    constructor
    · rintro ⟨v,hv,eq⟩
      rwa [mul_left_cancel₀ ht.ne' eq] at hv
    · intro hz
      exact ⟨z,hz,rfl⟩
  have step (x y j : ℤ) : t*y+j*(t*y-t*x)=t*(y+j*(y-x)) := by ring
  constructor
  · rintro ⟨x,hx,y,hy,lt,hz,hw⟩
    rw [scale_values,List.mem_map] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    rw [step] at hz hw
    exact ⟨u,hu,v,hv,(mul_lt_mul_iff_right₀ ht).mp lt,(mem _).mp hz,(mem _).mp hw⟩
  · rintro ⟨x,hx,y,hy,lt,hz,hw⟩
    exact ⟨t*x,(mem _).mpr hx,t*y,(mem _).mpr hy,mul_lt_mul_of_pos_left lt ht,
      by rw [step]; exact (mem _).mpr hz,by rw [step]; exact (mem _).mpr hw⟩

private theorem small_ray {k a b : ℤ} (hk : k=1 ∨ k=2) (hb : 0<b) (hle : b ≤ a)
    (h : Run k a b) : ∃ U V : ℤ, 0<V ∧ V ≤ U ∧ U ≤ 8 ∧ V*a=U*b := by
  obtain ⟨x,hx,y,hy,lt,_,last⟩ := h
  obtain ⟨i,j,hi,Hi,hj,Hj,ex⟩ := coefficients hx
  obtain ⟨l,m,hl,Hl,hm,Hm,ey⟩ := coefficients hy
  obtain ⟨n,o,hn,Hn,ho,Ho,ef⟩ := coefficients last
  let c := (k+2)*(l-i)-(n-i)
  let d := (k+2)*(m-j)-(o-j)
  have rel : c*a= -(d*b) := by
    rw [ex,ey] at ef
    dsimp [c,d]
    linear_combination ef
  have nc : c≠0 := by
    intro z
    have dz : d=0 := by simpa [z,hb.ne'] using rel.symm
    have same : l=i ∧ m=j := by
      dsimp [c] at z
      dsimp [d] at dz
      rcases hk with rfl|rfl <;> omega
    rw [ex,ey,same.1,same.2] at lt
    omega
  have val := congrArg abs rel
  rw [abs_neg,abs_mul,abs_mul,abs_of_pos (hb.trans_le hle),abs_of_pos hb] at val
  have vb : 0 < |c| := abs_pos.mpr nc
  have le : |c| ≤ |d| := by
    by_contra! h
    exact (mul_lt_mul_of_pos_right h hb).not_ge ((mul_le_mul_of_nonneg_left hle vb.le).trans_eq val)
  refine ⟨|d|,|c|,vb,le,?_,val⟩
  rw [abs_le]
  dsimp [d]
  rcases hk with rfl|rfl <;> constructor <;> omega

private instance (k a b : ℤ) : Decidable (Run k a b) := by unfold Run; infer_instance
private instance (k a b : ℤ) : Decidable (Listed k a b) := by unfold Listed; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem bounded :
    ∀ k ∈ ([1,2] : List ℤ), ∀ u ∈ ([1,2,3,4,5,6,7,8] : List ℤ),
      ∀ v ∈ ([1,2,3,4,5,6,7,8] : List ℤ), v ≤ u → (Run k u v ↔ Listed k u v) := by
  decide +kernel

/-- No bound on a, b or the positive step is imposed. Repeated entries elsewhere are allowed. -/
theorem run_iff_listed {k a b : ℤ} (hk : k=1 ∨ k=2) (hb : 0<b) (hle : b ≤ a) :
    Run k a b ↔ Listed k a b := by
  constructor
  · intro h
    obtain ⟨u,v,hv,vu,ub,eq⟩ := small_ray hk hb hle h
    have transfer : Run k u v := by
      apply (run_scale (t:=b) hb).mp
      rw [mul_comm b u,←eq,mul_comm b v]
      exact (run_scale hv).mpr h
    have mem8 (n : ℤ) (lo : 0<n) (hi : n ≤ 8) : n∈([1,2,3,4,5,6,7,8] : List ℤ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
    have listed := (bounded k (by simpa using hk) u (mem8 _ (hv.trans_le vu) ub)
      v (mem8 _ hv (vu.trans ub)) vu).mp transfer
    unfold Listed at listed ⊢
    rcases listed with h|h|h|h|h|h|⟨h,h'⟩
    all_goals first
      | left; apply mul_left_cancel₀ (a:=v) hv.ne'; linear_combination eq + b*h
      | right; left; apply mul_left_cancel₀ (a:=v) hv.ne'; linear_combination 3*eq + b*h
      | right; right; left; apply mul_left_cancel₀ (a:=v) hv.ne'; linear_combination 2*eq + b*h
      | right; right; right; left; apply mul_left_cancel₀ (a:=v) hv.ne'; linear_combination eq + b*h
      | right; right; right; right; left; apply mul_left_cancel₀ (a:=v) hv.ne'; linear_combination eq + b*h
      | right; right; right; right; right; left; apply mul_left_cancel₀ (a:=v) hv.ne'; linear_combination eq + b*h
      | right; right; right; right; right; right; refine ⟨h,?_⟩
        apply mul_left_cancel₀ (a:=v) hv.ne'; linear_combination eq + b*h'
  · intro h
    have lift (u v : ℤ) (hu : 0<u) (hv : 0<v) (vu : v ≤ u) (ub : u ≤ 8)
        (eq : v*a=u*b) (hh : Listed k u v) : Run k a b := by
      have mem8 (n : ℤ) (lo : 0<n) (hi : n ≤ 8) : n∈([1,2,3,4,5,6,7,8] : List ℤ) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
      apply (run_scale hv).mp
      rw [eq,mul_comm u b,mul_comm v b]
      exact (run_scale hb).mpr ((bounded k (by simpa using hk) u (mem8 _ hu ub) v
        (mem8 _ hv (vu.trans ub)) vu).mpr hh)
    rcases h with h|h|h|h|h|h|⟨h,h'⟩
    · exact lift 1 1 (by decide) (by decide) (by decide) (by decide) (by omega) (by simp [Listed])
    · exact lift 4 3 (by decide) (by decide) (by decide) (by decide) h (by norm_num [Listed])
    · exact lift 3 2 (by decide) (by decide) (by decide) (by decide) h (by norm_num [Listed])
    · exact lift 2 1 (by decide) (by decide) (by decide) (by decide) (by omega) (by norm_num [Listed])
    · exact lift 3 1 (by decide) (by decide) (by decide) (by decide) (by omega) (by norm_num [Listed])
    · exact lift 4 1 (by decide) (by decide) (by decide) (by decide) (by omega) (by norm_num [Listed])
    · exact lift 6 1 (by decide) (by decide) (by decide) (by decide) (by omega) (by simp [Listed,h])

#print axioms run_iff_listed
end MagicSquareCenter.FourCell
