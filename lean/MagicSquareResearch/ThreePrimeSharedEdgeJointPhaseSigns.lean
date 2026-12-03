import MagicSquareResearch.ThreePrimeSharedEdgeJointPhaseOrbits

/-! A sign condition on the opposite-sign conjugate-corner orbit. -/
namespace ThreePrimeResidual.SharedEdge.JointPhase
open JointInterior (Equation PairsChecked reducedBlocks)
open ThreePrimeResidual.SharedEdge.Balanced (Sign sign_mul)
open SharedCornerBalanced (side)

private def touches (i j k : Fin 3) : Prop := (i=k ∧ j=2) ∨ (i=2 ∧ j=k)

private theorem moved_pairs (g : Move) :
    let o := move g (canonical 5)
    o.2.2 0≠o.2.2 1 ∧ ∃ i j k l,
      Pair o.1 o.2.1 i j ∧ Pair o.2.1 o.1 k l ∧
        ((touches i j 0 ∧ touches k l 1) ∨ (touches i j 1 ∧ touches k l 0)) := by
  rcases g with ⟨r,p,q,c,s⟩
  let i : Fin 3 := if r then 0 else 1
  let j : Fin 3 := if r then 1 else 0
  let a := if c then cornerSwap i else i
  let b := if c then cornerSwap j else j
  refine ⟨?_,if q then a else 2,if q then 2 else a,if p then b else 2,if p then 2 else b,?_⟩
  all_goals
    try unfold touches Pair
    cases r <;> cases p <;> cases q <;> cases c <;> cases s <;> decide +kernel

private theorem edge_pairs :
    ∀ o : Orientation, separate o → orbit o=5 →
      o.2.2 0≠o.2.2 1 ∧ ∃ i j k l,
        Pair o.1 o.2.1 i j ∧ Pair o.2.1 o.1 k l ∧
        ((touches i j 0 ∧ touches k l 1) ∨ (touches i j 1 ∧ touches k l 0)) := by
  intro o h k
  obtain ⟨g,G⟩ := orbit_complete o h
  rw [k] at G
  rw [←G]
  exact moved_pairs g

private theorem multiply_blocks {n : ℕ} (f : G →+* ZMod n) {P Q : G}
    {b c : Fin 3 → Bool} {i j : Fin 3} {e : Fin 3 → ℤ}
    (H : Pair b c i j) (E : Equation f Q e i j) :
    (coefficient j:ZMod n)*f (reducedBlocks P Q b c i)=
      ((e i*e j:ℤ):ZMod n)*(coefficient i:ZMod n)*f (reducedBlocks P Q b c j) := by
  obtain ⟨eq,a,z⟩ := H
  simp only [reducedBlocks,map_mul,←eq,show side Q (c i)=Q by simp [a,side],
    show side Q (c j)=star Q by simp [z,side],←star_pow]
  exact (by linear_combination f (side P (b i)^8)*E)

private theorem edge_twice {n : ℕ} {f : G →+* ZMod n} {B : Fin 3 → G}
    {i j k : Fin 3} (T : touches i j k) (nk : k≠2) {e : Fin 3 → ℤ}
    (S : ∀ i, Sign (e i))
    (E : (coefficient j:ZMod n)*f (B i)=
      ((e i*e j:ℤ):ZMod n)*(coefficient i:ZMod n)*f (B j)) :
    2*f (B k)=((e k*e 2:ℤ):ZMod n)*f (B 2) := by
  rcases T with ⟨h,j'⟩|⟨h,j'⟩
  · rw [h,j'] at E
    simpa only [show coefficient 2=2 by decide,show coefficient k=1 by simp [coefficient,nk],
      Int.cast_ofNat,Int.cast_one,mul_one] using E
  · rw [h,j'] at E
    have K : f (B 2)=((e 2*e k:ℤ):ZMod n)*2*f (B k) := by
      simpa only [show coefficient 2=2 by decide,show coefficient k=1 by simp [coefficient,nk],
        Int.cast_ofNat,Int.cast_one,one_mul] using E
    rw [mul_comm (e k) (e 2)]
    rcases sign_mul (S 2) (S k) with h|h
    · simpa [h] using K.symm
    · rw [h] at K ⊢
      push_cast at K ⊢
      linear_combination K

private theorem sixteenth_residue {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {t : ZMod (r^2)} (E : t^8= -1) : r%16=1 := by
  let : Fact r.Prime := ⟨hr⟩
  let f : ZMod (r^2) →+* ZMod r := ZMod.castHom (dvd_pow_self r (by decide : 2≠0)) (ZMod r)
  let a := f t
  have H : a^8= -1 := by simpa only [a,map_pow,map_one,map_neg] using congrArg f E
  have an : a≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at H
    exact one_ne_zero (neg_eq_zero.mp H.symm)
  have no : (-1:ZMod r)≠1 := by
    intro h
    have H0 : (2:ZMod r)=0 := by linear_combination -h
    have u := (EFEExceptional.two_unit hr ro).map f
    apply u.ne_zero
    rwa [map_ofNat]
  have A16 : a^(2^4)=1 := by rw [show (2:ℕ)^4=8*2 by decide,pow_mul,H]; norm_num
  have D := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one an)
  obtain ⟨k,hk,K⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one A16)
  have k4 : k=4 := by
    by_contra! h
    have A8 : a^8=1 := orderOf_dvd_iff_pow_eq_one.mp
      (show orderOf a∣2^3 by rw [K]; exact pow_dvd_pow 2 (by omega))
    exact no (H.symm.trans A8)
  have D' : 16∣r-1 := by simpa [K,k4] using D
  have r2 := hr.two_le
  omega

set_option maxHeartbeats 850000 in
/-- The two unequal comparisons at the simple-prime square force an
eighth power of a unit to be -1 in orbit 5. -/
theorem opposite_sign_mod_sixteen {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pr : p≠r) (qr : q≠r) (ro : r%2=1)
    {P Q : G} (NP : normZ P=p) (NQ : normZ Q=q)
    {b c : Fin 3 → Bool} {e : Fin 3 → ℤ}
    (inj : Function.Injective (fun i => (b i,c i))) (S : ∀ i, Sign (e i))
    (O : orbit (b,c,fun i => decide (e i=1))=5)
    {f : G →+* ZMod (r^2)}
    (F : PairsChecked p q r Q f e b c) (J : PairsChecked q p r P f e c b) : r%16=1 := by
  obtain ⟨sig,i,j,k,l,H,K,C⟩ := edge_pairs (b,c,fun i => decide (e i=1)) inj O
  have ne : e 0≠e 1 := by intro h; exact sig (by simp [h])
  obtain ⟨_,_,E,_,_⟩ := F i j H
  obtain ⟨_,_,E',_,_⟩ := J k l K
  let B := reducedBlocks P Q b c
  have Z := multiply_blocks f (P:=P) H E
  have Z' := multiply_blocks f (P:=Q) K E'
  have sw (a : Fin 3) : reducedBlocks Q P c b a=B a := by
    unfold B reducedBlocks
    rw [mul_comm]
  rw [sw,sw] at Z'
  have CZ : (2*f (B 0)=((e 0*e 2:ℤ):ZMod (r^2))*f (B 2)) ∧
      (2*f (B 1)=((e 1*e 2:ℤ):ZMod (r^2))*f (B 2)) := by
    rcases C with ⟨A,B'⟩|⟨A,B'⟩
    · exact ⟨edge_twice A (by decide) S Z,edge_twice B' (by decide) S Z'⟩
    · exact ⟨edge_twice B' (by decide) S Z',edge_twice A (by decide) S Z⟩
  have AB : e 0= -e 1 := by
    rcases S 0 with A|A <;> rcases S 1 with C|C
    · exact (ne (A.trans C.symm)).elim
    · rw [A,C,neg_neg]
    · rw [A,C]
    · exact (ne (A.trans C.symm)).elim
  have Hneg : f (B 0)= -f (B 1) := by
    apply (EFEExceptional.two_unit hr ro).mul_right_inj.mp
    obtain ⟨A,C⟩ := CZ
    rw [AB] at A
    push_cast at A C
    linear_combination A+C
  let V := side P (b 1)*side Q (c 1)
  let U := side P (b 0)*side Q (c 0)
  have B0 : B 0=U^8 := by simp [B,reducedBlocks,U,mul_pow]
  have B1 : B 1=V^8 := by simp [B,reducedBlocks,V,mul_pow]
  have uV : IsUnit (f V) := by
    rw [show V=side P (b 1)*side Q (c 1) from rfl,map_mul]
    exact ((norm_units hr hp pr.symm ((SharedCornerBalanced.norm_side ..).trans NP) f).1.mul
      (norm_units hr hq qr.symm ((SharedCornerBalanced.norm_side ..).trans NQ) f).1)
  obtain ⟨t,ht⟩ := EFEExceptional.unit_ratio uV
  apply sixteenth_residue hr ro (t:=t)
  apply (uV.pow 8).mul_left_inj.mp
  rw [←mul_pow,ht]
  rw [B0,B1,map_pow,map_pow] at Hneg
  simpa only [neg_one_mul] using Hneg

#print axioms opposite_sign_mod_sixteen
end ThreePrimeResidual.SharedEdge.JointPhase

