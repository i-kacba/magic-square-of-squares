import MagicSquareResearch.Edge01SelmerRankHalfRoots

/-! Removing a rational norm scalar and selecting the prescribed quadratic sheet. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
open scoped Classical
noncomputable section

private abbrev P := ℚ[X]
private abbrev shift (b : ℚ) : P := X+C b
private def line (b r s : ℚ) : P := C r+C s*shift b
private abbrev residue (u : P) := Ideal.Quotient.mk (Ideal.span {u})

private theorem residue_eq {u p q : P} : residue u p=residue u q ↔ u∣p-q :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).trans Ideal.mem_span_singleton

private theorem residue_self (u : P) : residue u u=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self u)

private theorem divsub_eval {u p q : P} {x : ℚ}
    (h : u∣p-q) (root : u.eval x=0) : p.eval x=q.eval x := by
  obtain ⟨f,hf⟩ := h
  have E := congrArg (eval x) hf
  exact sub_eq_zero.mp (by simpa only [eval_sub,eval_mul,root,zero_mul] using E)

private theorem line_expansion (b r s : ℚ) : line b r s=C s*X+C (r+s*b) := by
  simp only [line,map_add,map_mul]
  ring

private theorem line_dvd_zero {u : P} (d : u.natDegree=2) {b r s : ℚ}
    (h : u∣line b r s) : r=0 ∧ s=0 := by
  have Z : line b r s=0 := by
    by_contra nz
    have low := natDegree_le_of_dvd h nz
    have top := natDegree_add_le (C s*X) (C (r+s*b))
    rw [line_expansion,d] at low
    have K := (natDegree_C_mul_le s (X:P)).trans_eq natDegree_X
    simp only [natDegree_C] at top
    omega
  have S : s=0 := by
    have K := congrArg (fun p : P => p.coeff 1) Z
    simpa [line_expansion,coeff_C_mul,coeff_X] using K
  exact ⟨C_eq_zero.mp (by simpa [line,S] using Z),S⟩

private theorem line_remainder {u : P} (M : u.Monic) (du : u.natDegree=2) (b : ℚ) (p : P) :
    ∃ r s : ℚ, u∣p-line b r s := by
  let R := p %ₘ u
  have u1 : u≠1 := by intro h; rw [h,natDegree_one] at du; omega
  have lt := natDegree_modByMonic_lt p M u1
  change R.natDegree<u.natDegree at lt
  have T := eq_X_add_C_of_natDegree_le_one (p:=R) (by omega)
  let r := R.coeff 0-R.coeff 1*b
  let s := R.coeff 1
  have E : line b r s=R := by
    rw [line_expansion,show r+s*b=R.coeff 0 by dsimp [r,s]; ring]
    exact T.symm
  exact ⟨r,s,by rw [E]; exact dvd_sub_comm.mp (dvd_modByMonic_sub p u)⟩

private theorem residue_shift_sq {u : P} {b D : ℚ} (form : u=(shift b)^2-C D) :
    (residue u (shift b))^2=residue u (C D) := by
  rw [←map_pow, residue_eq,←form]

private theorem line_square_relation {u : P} {b D r s n : ℚ}
    (form : u=(shift b)^2-C D) (du : u.natDegree=2)
    (h : u∣line b r s ^2-C n) : r^2+D*s^2=n ∧ 2*r*s=0 := by
  have E : line b r s ^2-C n = line b (r^2+D*s^2-n) (2*r*s)+u*C (s^2) := by
    rw [form]
    simp only [line,map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have div : u∣line b (r^2+D*s^2-n) (2*r*s) := by
    rw [E] at h
    convert dvd_sub h (dvd_mul_right u (C (s^2))) using 1
    ring
  obtain ⟨p,q⟩ := line_dvd_zero du div
  exact ⟨sub_eq_zero.mp p,q⟩

private theorem norm_scale_const {u F v W₀ S₀ : P} {n t : ℚ}
    (nt : n=t^2) (t0 : t≠0) (hn : W₀^2-u*S₀^2=C n*F)
    (sheet : residue u W₀=residue u (C t)*residue u v) :
    ∃ W S : P, W^2-u*S^2=F ∧ u∣W-v := by
  let inv := C t⁻¹
  have cancel : inv*C t=1 := by
    dsimp [inv]
    rw [←map_mul,inv_mul_cancel₀ t0,map_one]
  have scale : inv^2*C n=1 := by
    rw [nt,map_pow,←mul_pow,cancel,one_pow]
  refine ⟨inv*W₀,inv*S₀,?_,?_⟩
  · calc
      _ = inv^2*(W₀^2-u*S₀^2) := by ring
      _ = F := by rw [hn,←mul_assoc,scale,one_mul]
  · apply residue_eq.mp
    rw [map_mul,sheet,←mul_assoc,←map_mul,cancel,map_one,one_mul]

private theorem norm_scale_shift {u F v W₀ S₀ : P} {b D n s : ℚ}
    (form : u=(shift b)^2-C D) (D0 : D≠0)
    (nt : n=D*s^2) (s0 : s≠0) (hn : W₀^2-u*S₀^2=C n*F)
    (sheet : residue u W₀=residue u (C s)*(residue u (shift b))*residue u v) :
    ∃ W S : P, W^2-u*S^2=F ∧ u∣W-v := by
  let L := shift b
  let inv := C ((s*D)⁻¹)
  have FL : L^2-u=C D := by rw [form]; ring
  have const : ((s*D)⁻¹)^2*D*n=1 := by
    rw [nt]
    field_simp [s0,D0]
  have scale : inv^2*C D*C n=1 := by
    dsimp [inv]
    rw [←map_pow,←map_mul,←map_mul,const,map_one]
  have cancel : inv*C s*C D=1 := by
    dsimp [inv]
    rw [mul_assoc,←map_mul,←map_mul,inv_mul_cancel₀ (mul_ne_zero s0 D0),map_one]
  refine ⟨inv*(L*W₀-u*S₀),inv*(L*S₀-W₀),?_,?_⟩
  · calc
      _ = inv^2*(L^2-u)*(W₀^2-u*S₀^2) := by ring
      _ = F := by rw [FL,hn,←mul_assoc,scale,one_mul]
  · let q := residue u
    apply residue_eq.mp
    change q (inv*(L*W₀-u*S₀))=q v
    have Z : q u=0 := residue_self u
    have Lq : (q L)^2=q (C D) := residue_shift_sq form
    have Wq : q W₀=q (C s)*q L*q v := sheet
    simp only [map_mul,map_sub,Z,zero_mul,sub_zero,Wq]
    calc
      _ = q inv*q (C s)*(q L)^2*q v := by ring
      _ = _ := by rw [Lq,←map_mul,←map_mul,cancel,map_one,one_mul]

private theorem normalize_from_inverse {u F v W₀ S₀ I : P} {b D n : ℚ}
    (form : u=(shift b)^2-C D) (D0 : D≠0) (M : u.Monic) (du : u.natDegree=2)
    (inv : residue u v*residue u I=1)
    (ws : residue u W₀^2=residue u (C n)*residue u v^2)
    (n0 : n≠0) (hn : W₀^2-u*S₀^2=C n*F) :
    ∃ W S : P, W^2-u*S^2=F ∧ u∣W-v := by
  let q := residue u
  obtain ⟨r,s,rep⟩ := line_remainder M du b (W₀*I)
  have E : q (W₀*I)=q (line b r s) := residue_eq.mpr rep
  have sq : (q (W₀*I))^2=q (C n) := by
    rw [map_mul,mul_pow,ws,mul_assoc,←mul_pow,inv,one_pow,mul_one]
  have eq : q (line b r s)*q v=q W₀ := by
    rw [←E,map_mul,mul_assoc,mul_comm (q I),inv,mul_one]
  have dd : u∣line b r s ^2-C n := residue_eq.mp (by rw [map_pow,←E,sq])
  obtain ⟨K,L⟩ := line_square_relation form du dd
  by_cases sz : s=0
  · have nt : n=r^2 := by simpa [sz] using K.symm
    have r0 : r≠0 := by intro z; exact n0 (by simp [nt,z])
    apply norm_scale_const nt r0 hn
    simpa [line,sz] using eq.symm
  · have rz : r=0 := by
      exact ((mul_eq_zero.mp L).resolve_right sz |> mul_eq_zero.mp).resolve_left (by norm_num)
    have nt : n=D*s^2 := by simpa [rz] using K.symm
    apply norm_scale_shift form D0 nt sz hn
    simpa [line,rz] using eq.symm

private theorem shifted_form {u : P} (M : u.Monic) (du : u.natDegree=2)
    (sep : ∀ a : ℚ, u≠(X-C a)^2) :
    ∃ b D : ℚ, D≠0 ∧ u=(shift b)^2-C D := by
  let b := u.coeff 1/2
  let D := b^2-u.coeff 0
  have C2 : u.coeff 2=1 := du ▸ M.coeff_natDegree
  have E := as_sum_range_C_mul_X_pow' u (show u.natDegree<3 by omega)
  have U : u=X^2+C (u.coeff 1)*X+C (u.coeff 0) := by
    simpa [Finset.sum_range_succ,C2,add_comm,add_assoc,add_left_comm] using E
  have b1 : u.coeff 1=2*b := by dsimp [b]; ring
  have shape : u=(shift b)^2-C D := by
    rw [U,b1]
    simp only [D,map_sub,map_mul,map_pow,map_ofNat]
    ring
  refine ⟨b,D,?_,shape⟩
  intro z
  apply sep (-b)
  simp [shape,z,map_neg,sub_neg_eq_add]

/-- Normalize a rational norm scalar while preserving the original sheet
of a squarefree monic quadratic relative to which the ordinate is nonzero. -/
theorem normalize_quadratic_norm {u v F W₀ S₀ : ℚ[X]} {n : ℚ}
    (M : u.Monic) (du : u.natDegree=2) (sep : ∀ a : ℚ, u≠(X-C a)^2)
    (vn : ¬u∣v) (valid : u∣F-v^2) (oddF : Odd F.natDegree)
    (n0 : n≠0) (hn : W₀^2-u*S₀^2=C n*F) :
    ∃ W S : ℚ[X], S≠0 ∧ W^2-u*S^2=F ∧ u∣W-v := by
  obtain ⟨b,D,D0,form⟩ := shifted_form M du sep
  let q := residue u
  have dd : u∣W₀^2-C n*v^2 := by
    have E : W₀^2-C n*v^2=u*S₀^2+C n*(F-v^2) := by linear_combination hn
    rw [E]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right valid _)
  have ws : q W₀^2=q (C n)*q v^2 := by
    simpa only [map_pow,map_mul] using residue_eq.mpr dd
  obtain ⟨p,t,vr⟩ := line_remainder M du b v
  have E : q v=q (line b p t) := residue_eq.mpr vr
  let delta := p^2-D*t^2
  have target : ∃ W S : P, W^2-u*S^2=F ∧ u∣W-v := by
    by_cases h : delta=0
    · have tz : t≠0 := by
        intro z
        have Pz : p=0 := by simpa [delta,z] using h
        apply vn
        simpa [line,Pz,z] using vr
      have pz : p≠0 := by
        intro z
        apply mul_ne_zero D0 (pow_ne_zero 2 tz)
        dsimp [delta] at h
        rw [z,zero_pow (by decide : 2≠0),zero_sub,neg_eq_zero] at h
        exact h
      let z := p/t
      have Pz : p=z*t := by dsimp [z]; rw [div_mul_cancel₀ _ tz]
      have zD : z^2=D := by
        dsimp [z]
        rw [div_pow]
        apply (div_eq_iff (pow_ne_zero 2 tz)).mpr
        exact sub_eq_zero.mp h
      let minus := -b-z
      let plus := -b+z
      have rootm : u.eval minus=0 := by
        rw [form]
        simp only [eval_sub,eval_pow,eval_add,eval_X,eval_C]
        dsimp [minus]
        linear_combination zD
      have rootp : u.eval plus=0 := by
        rw [form]
        simp only [eval_sub,eval_pow,eval_add,eval_X,eval_C]
        dsimp [plus]
        linear_combination zD
      have vm : v.eval minus=0 := by
        rw [divsub_eval vr rootm]
        simp only [line,eval_add,eval_mul,eval_C,eval_X]
        dsimp [minus]
        linear_combination Pz
      have vp : v.eval plus=2*p := by
        rw [divsub_eval vr rootp]
        simp only [line,eval_add,eval_mul,eval_C,eval_X]
        dsimp [plus]
        linear_combination -Pz
      have square (x : ℚ) (root : u.eval x=0) :
          (W₀.eval x)^2=n*(v.eval x)^2 := by
        simpa only [eval_pow,eval_mul,eval_C] using divsub_eval dd root
      have wm : W₀.eval minus=0 := by
        have H := square minus rootm
        rw [vm,zero_pow (by decide : 2≠0),mul_zero] at H
        exact (pow_eq_zero_iff (by decide : 2≠0)).mp H
      obtain ⟨r,s,wr⟩ := line_remainder M du b W₀
      have Rz : r=s*z := by
        rw [divsub_eval wr rootm] at wm
        simp only [line,eval_add,eval_mul,eval_C,eval_X] at wm
        dsimp [minus] at wm
        linear_combination wm
      let k := s/t
      have kt : k*t=s := div_mul_cancel₀ _ tz
      have kp : k*p=r := by
        rw [Pz,mul_left_comm,kt,Rz]
        ring
      have lines : line b r s=C k*line b p t := by
        simp only [line,mul_add,←mul_assoc,←map_mul,kp,kt]
      have Q : q W₀=q (C k*v) := by
        rw [residue_eq.mpr wr,lines,map_mul,←E,←map_mul]
      have ksq : n=k^2 := by
        have ex := divsub_eval (residue_eq.mp Q) rootp
        rw [eval_mul,eval_C] at ex
        have H := square plus rootp
        rw [ex,mul_pow] at H
        have nz : v.eval plus≠0 := by rw [vp]; exact mul_ne_zero (by norm_num) pz
        exact (mul_right_cancel₀ (pow_ne_zero 2 nz) H).symm
      have k0 : k≠0 := by intro z; exact n0 (by simp [ksq,z])
      exact norm_scale_const ksq k0 hn (by simpa only [map_mul] using Q)
    · let I := C delta⁻¹*line b p (-t)
      have product : line b p t*line b p (-t)=C delta-u*C (t^2) := by
        rw [form]
        simp only [delta,line,map_neg,map_sub,map_mul,map_pow]
        ring
      have Pq : q (line b p t)*q (line b p (-t))=q (C delta) := by
        rw [←map_mul,product,map_sub,map_mul]
        change _ - residue u u*q (C (t^2))=_
        rw [residue_self,zero_mul,sub_zero]
      have inv : q v*q I=1 := by
        change q v*q (C delta⁻¹*line b p (-t))=1
        rw [E,map_mul,mul_left_comm,Pq,←map_mul,←map_mul,inv_mul_cancel₀ h,map_one]
        exact map_one q
      exact normalize_from_inverse form D0 M du inv ws n0 hn
  obtain ⟨W,S,E,sheet⟩ := target
  refine ⟨W,S,?_,E,sheet⟩
  intro zero
  rw [zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at E
  have deg := congrArg natDegree E
  rw [natDegree_pow] at deg
  obtain ⟨k,hk⟩ := oddF
  omega

#print axioms normalize_quadratic_norm

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
