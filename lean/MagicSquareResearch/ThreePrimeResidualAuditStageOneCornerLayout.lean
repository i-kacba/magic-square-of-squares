import MagicSquareResearch.ThreePrimeResidualAuditStageOneCorner

/-! The two physical edge orders give the same corner-height argument. -/
namespace ThreePrimeResidual.AuditStageOne

def coord (A w : G) : ℤ := (A*w).im

private theorem coord_neg (A w : G) : coord A (-w) = -coord A w := by simp [coord]
private theorem coord_add (A u v : G) : coord A (u+v) = coord A u+coord A v := by simp [coord,mul_add]
private theorem coord_sub (A u v : G) : coord A (u-v) = coord A u-coord A v := by simp [coord,mul_sub]

theorem swap_corners {R : Type*} [Ring R] {a b c d : R} (h : Layout a b c d) :
    Layout b a c d := by
  obtain ⟨u,v,hu,hv,hc,hd⟩ := h
  refine ⟨v,u,hv,hu,by simpa only [add_comm u v] using hc,?_⟩
  rcases hd with e | e
  · exact Or.inr (by rw [e]; abel)
  · exact Or.inl (by rw [e]; abel)

private theorem choose_sign (A X : G) {d e : ℤ} (h : PM d e) (j : PM e (coord A X)) :
    ∃ Z : G, PM Z X ∧ coord A Z=d := by
  have K : PM d (coord A X) := by
    rcases h with q|q <;> rcases j with p|p <;> simp [q,p,PM]
  rcases K with e | e
  · exact ⟨X,Or.inl rfl,e.symm⟩
  · exact ⟨-X,Or.inr rfl,by rw [coord_neg,←e]⟩

private theorem unit_square_norm (w : G) (m : ℤ) (hw : normZ w=m) {Z : G} (h : PM Z (w^2)) :
    normZ Z=m^2 := by
  rcases h with e|e
  · rw [e,normZ_pow,hw]
  · have eq : normZ (-w^2)=normZ (w^2) := by simp [normZ]
    rw [e,eq,normZ_pow,hw]

private theorem odd_square_zmod_two (w : G) (hw : Odd (normZ w)) {Z : G} (h : PM Z (w^2)) :
    ∃ Y : G, Z=1+2*Y := by
  obtain ⟨k,hk⟩ := hw
  let Y : G := ⟨k-w.im^2,w.re*w.im⟩
  have eq : w^2=1+2*Y := by
    have hr : w.re^2+w.im^2=2*k+1 := hk
    ext <;> simp [Y,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> nlinarith only [hr]
  rcases h with e|e
  · exact ⟨Y,e.trans eq⟩
  · refine ⟨-1-Y,?_⟩
    rw [e,eq]
    ring

/-- At the exceptional corner, its nonzero offset is divisible by s².
The other corner and both edges are extreme at s; the input projections
are their exact aligned residual squares, up to sign. -/
theorem corner_from_projections {s n : ℕ} (hs : s.Prime) (so : s%2=1) (hn : 4≤n)
    {a b c d : G} (na : normZ a=(s:ℤ)) (P : Component s a) {m : ℤ}
    (nb : normZ b=m) (nc : normZ c=m) (nd : normZ d=m)
    (odd : Odd m) (unit : IsUnit (P.f b)) {d0 d1 d2 d3 : ℤ}
    (physical : Layout d0 d1 d2 d3) (nonzero : d0≠0) (divides : (s:ℤ)^2 ∣ d0)
    (h1 : PM d1 (coord ((star a)^n) (b^2)))
    (h2 : PM d2 (coord ((star a)^n) (c^2)))
    (h3 : PM d3 (coord ((star a)^n) (d^2))) :
    (s:ℤ)^(n+8) < 4*m^2 := by
  obtain ⟨u,v,hu,hv,hp,hm⟩ := physical
  let A := (star a)^n
  obtain ⟨F,Fsign,Fproj⟩ := choose_sign A (c^2) (ThreePrimeResidual.pm_symm hp) h2
  obtain ⟨G',Gsign,Gproj⟩ := choose_sign A (d^2) (ThreePrimeResidual.pm_symm hm) h3
  obtain ⟨H,Hsign,Hproj⟩ := choose_sign A (b^2) hv h1
  have normF := unit_square_norm c m nc Fsign
  have normG := unit_square_norm d m nd Gsign
  have normH := unit_square_norm b m nb Hsign
  have bh : IsUnit (P.f H) := by
    rcases Hsign with e|e
    · simpa [e,map_pow] using unit.pow 2
    · simpa [e,map_pow] using (unit.pow 2).neg
  obtain ⟨f,hf⟩ := odd_square_zmod_two c (by rw [nc]; exact odd) Fsign
  obtain ⟨g,hg⟩ := odd_square_zmod_two d (by rw [nd]; exact odd) Gsign
  let U := 1+f+g
  let V := f-g
  have Fsum : F=U+V := by rw [hf]; dsimp [U,V]; ring
  have Gdiff : G'=U-V := by rw [hg]; dsimp [U,V]; ring
  rw [Fsum,coord_add] at Fproj
  rw [Gdiff,coord_sub] at Gproj
  have pu : coord A U=u := by linarith only [Fproj,Gproj]
  have pv : coord A V=v := by linarith only [Fproj,Gproj]
  have uz : U≠0 := by
    intro E
    rw [E,coord,mul_zero] at pu
    have e : u=0 := pu.symm
    rcases hu with eq|eq <;> rw [e] at eq <;> omega
  have dv : (s:ℤ)^2 ∣ coord A U := by
    rw [pu]
    rcases hu with e|e <;> simp [e,divides]
  have link : (A*(V-H)).im=0 := by
    change coord A (V-H)=0
    rw [coord_sub,pv,Hproj,sub_self]
  rw [Fsum] at normF
  rw [Gdiff] at normG
  have both : normZ U+normZ V=normZ H := by
    rw [normH]
    simp [normZ] at normF normG ⊢
    nlinarith only [normF,normG]
  have ortho : U*star V+star U*V=0 := by
    simp [normZ] at normF normG
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> nlinarith only [normF,normG]
  simpa only [normH] using corner_quotient_height hs so hn na P uz bh ortho both dv link

#print axioms corner_from_projections
end ThreePrimeResidual.AuditStageOne
