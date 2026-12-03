import MagicSquareResearch.ExtremePrimeRecovery

/-! Exact elimination of a prime that has extreme weight in every column. -/
namespace ThreePrimeResidual.FullPrime

def signed {R : Type*} [Neg R] (s : Bool) (x : R) := if s then -x else x

def proj (B C : G) : ℤ := (star B*C).im

def errorPlus (z : Fin 4 → G) (s t : Bool) := z 0 + signed s (z 1) - signed t (z 2)
def errorMinus (z : Fin 4 → G) (s t : Bool) := z 0 - signed s (z 1) - signed t (z 3)

private theorem normalize (a b c d : ℤ) :
    Layout a b c d ↔ ∃ s t v : Bool,
      a + signed s b = signed t c ∧ a - signed s b = signed v d := by
  constructor
  · rintro ⟨x,y,hx,hy,hc,hd⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hc with hc|hc <;> rcases hd with hd|hd <;>
      subst_vars <;> simp [Bool.exists_bool,signed] <;> omega
  · rintro ⟨s,t,v,h,k⟩
    refine ⟨a,signed s b,Or.inl rfl,?_,?_,?_⟩
    · cases s <;> simp [signed,PM]
    · rw [h]; cases t <;> simp [signed,PM]
    · rw [k]; cases v <;> simp [signed,PM]

private theorem proj_coords (B C : G) : proj B C=B.re*C.im-B.im*C.re := by
  simp [proj,Zsqrtd.im_mul,sub_eq_add_neg]

private theorem sum_proj (B : G) (z : Fin 4 → G) (s t : Bool) :
    proj B (errorPlus z s t)=proj B (z 0)+signed s (proj B (z 1))-signed t (proj B (z 2)) := by
  cases s <;> cases t <;> simp [proj,errorPlus,signed,mul_add,mul_sub] <;> ring
private theorem diff_proj (B : G) (z : Fin 4 → G) (s t : Bool) :
    proj B (errorMinus z s t)=proj B (z 0)-signed s (proj B (z 1))-signed t (proj B (z 3)) := by
  cases s <;> cases t <;> simp [proj,errorMinus,signed,mul_sub] <;> ring

theorem projected_layout_iff (B : G) (z : Fin 4 → G) :
    Layout (proj B (z 0)) (proj B (z 1)) (proj B (z 2)) (proj B (z 3)) ↔
      ∃ s t v : Bool, proj B (errorPlus z s t)=0 ∧ proj B (errorMinus z s v)=0 := by
  simp only [normalize,sum_proj,diff_proj,sub_eq_zero]

/-- Orient the four stripped columns towards the same factor of the full prime. -/
def strip (pos : Bool) (F : G) := if pos then star (F^2) else F^2
def attach (b : G) (pos : Bool) (F : G) := F*(if pos then b^2 else (star b)^2)

private theorem strip_pm (b F : G) (pos : Bool) :
    PM (offset (attach b pos F)) (proj (b^4) (strip pos F)) := by
  cases pos
  · apply Or.inl
    simp [offset,attach,strip,proj,star_pow,mul_pow,←pow_mul,mul_comm]
  · apply Or.inr
    have H (w : G) : w.im = -(star w).im := by simp
    rw [offset,H]
    simp [attach,strip,proj,star_pow,star_mul,mul_pow,←pow_mul]

private theorem pm_trans {x y z : ℤ} (h : PM x y) (k : PM y z) : PM x z := by
  unfold PM at *; grind
private theorem change_signs {a b c d A B C D : ℤ} (h0 : PM a A) (h1 : PM b B)
    (h2 : PM c C) (h3 : PM d D) (h : Layout a b c d) : Layout A B C D := by
  obtain ⟨u,v,hu,hv,hc,hd⟩ := h
  exact ⟨u,v,pm_trans hu h0,pm_trans hv h1,pm_trans (pm_symm h2) hc,pm_trans (pm_symm h3) hd⟩

private theorem strip_odd (pos : Bool) (F : G) (h : Odd (normZ F)) :
    Odd (strip pos F).re := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k-F.im^2,?_⟩
  cases pos <;> simp [strip,pow_two,Zsqrtd.re_mul] <;> unfold normZ at hk <;> linarith only [hk, sq_nonneg F.im]

private theorem errors_odd {z : Fin 4 → G} (h : ∀ j, Odd (z j).re) (s t : Bool) :
    Odd (errorPlus z s t).re ∧ Odd (errorMinus z s t).re := by
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  obtain ⟨c,hc⟩ := h 2
  obtain ⟨d,hd⟩ := h 3
  cases s <;> cases t <;> simp [errorPlus,errorMinus,signed,ha,hb,hc,hd,Int.odd_iff] <;> omega

private theorem recover_second {B S T : G} (hs : S.re≠0) (align : proj B S=0)
    (det : proj S T=0) : proj B T=0 := by
  have H : S.re * proj B T=0 := by
    simp only [proj_coords] at *
    linear_combination B.re*det+T.re*align
  exact (mul_eq_zero.mp H).resolve_left hs

private theorem odd_nz {x : ℤ} (h : Odd x) : x≠0 := by obtain ⟨k,h⟩ := h; omega

private theorem common_det {B S T : G} (nz : B≠0) (h : proj B S=0) (k : proj B T=0) :
    proj S T=0 := by
  simp only [proj_coords] at *
  have x : B.re*(S.re*T.im-S.im*T.re)=0 := by linear_combination S.re*k-T.re*h
  have y : B.im*(S.re*T.im-S.im*T.re)=0 := by linear_combination S.im*k-T.im*h
  rcases mul_eq_zero.mp x with hx|hx
  · rcases mul_eq_zero.mp y with hy|hy
    · exact (nz (by ext <;> simp_all)).elim
    · exact hy
  · exact hx

/-- At fixed remaining columns, eliminate the full prime from the determinant
and recover it from any possible sum-error direction. -/
theorem full_prime_test {q : ℕ} (hq : q.Prime) (odd : q%2=1) {b : G} (hn : normZ b=q)
    (pos : Fin 4 → Bool) (F : Fin 4 → G) (ho : ∀ j, Odd (normZ (F j))) :
    let w := fun j => offset (attach b (pos j) (F j))
    let z := fun j => strip (pos j) (F j)
    Layout (w 0) (w 1) (w 2) (w 3) ↔
      ∃ s t v : Bool, let S := errorPlus z s t; let T := errorMinus z s v
        proj S T=0 ∧ primitiveNorm S=q^4 ∧ primitiveNorm T=q^4 ∧ proj (b^4) S=0 := by
  dsimp only
  let z := fun j => strip (pos j) (F j)
  have ps (j : Fin 4) := strip_pm b (F j) (pos j)
  have hodd := fun j => strip_odd (pos j) (F j) (ho j)
  have Bne : b^4≠0 := by
    apply pow_ne_zero
    rintro rfl
    simp [normZ] at hn
    have := hq.pos
    omega
  constructor
  · intro h
    obtain ⟨s,t,v,hS,hT⟩ := (projected_layout_iff (b^4) z).mp
      (change_signs (ps 0) (ps 1) (ps 2) (ps 3) h)
    have oddS := (errors_odd (z:=z) hodd s t).1
    have oddT := (errors_odd (z:=z) hodd s v).2
    exact ⟨s,t,v,common_det Bne hS hT,recover_prime hq odd hn (fun H => (odd_nz oddS) (by rw [H]; rfl)) hS,
      recover_prime hq odd hn (fun H => (odd_nz oddT) (by rw [H]; rfl)) hT,hS⟩
  · rintro ⟨s,t,v,D,_,_,hS⟩
    have oddS := (errors_odd (z:=z) hodd s t).1
    apply change_signs (pm_symm (ps 0)) (pm_symm (ps 1)) (pm_symm (ps 2)) (pm_symm (ps 3))
    exact (projected_layout_iff (b^4) z).mpr ⟨s,t,v,hS,recover_second (odd_nz oddS) hS D⟩

#print axioms projected_layout_iff
#print axioms full_prime_test
end ThreePrimeResidual.FullPrime
