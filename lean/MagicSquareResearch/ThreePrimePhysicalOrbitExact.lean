import MagicSquareResearch.ThreePrimePhysicalOrbit

/-! A unary switching check proves invariance of the numerical orbit key. -/
namespace ThreePrimeResidual.Physical.Orbit

open ThreePrimeResidual.Audit

private def f (m : Fin 4) (x : D) : D :=
  orientD (match m.val with | 1 => sw true x | 3 => sw false x | _ => x)
private def g (m : Fin 4) (x : D) : D := orientD (sw (decide (2≤m.val)) (f m x))
private def pair (m : Fin 4) (x y : D) : ℕ := 41*(41*(m.val/2) + min x.val y.val) + max x.val y.val

private theorem rows (m : Fin 4) (x y : D) :
    first ⟨m,x,y⟩ = ⟨⟨2*(m.val/2),by omega⟩,min (f m x) (f m y),max (f m x) (f m y)⟩ := by
  fin_cases m <;> simp [first,moved,sorted,cols,f,perm]

private theorem pairComm (m : Fin 4) (x y : D) : pair m x y=pair m y x := by
  simp only [pair,min_comm y.val x.val,max_comm y.val x.val]

private theorem form (m : Fin 4) (x y : D) : rawKey m x y =
    min (pair m (f m x) (f m y)) (pair m (g m x) (g m y)) := by
  rw [←enc (s:=⟨m,x,y⟩)]
  have firstPack : pack (first ⟨m,x,y⟩)=pair m (f m x) (f m y) := by
    rw [rows]; simp [pack,pair]
  have nextMark (i : Fin 4) : (perm (decide (2 ≤ i.val)) ⟨2*(i.val/2),by have := i.isLt; omega⟩).val=2*(i.val/2) := by
    fin_cases i <;> simp [perm]
  have next : pack (second ⟨m,x,y⟩)=pair m (g m x) (g m y) := by
    dsimp only [second]
    rw [rows]
    rcases le_total (f m x) (f m y) with h|h
    · simp [pack,sorted,cols,pair,g,min_eq_left h,max_eq_right h,nextMark]
    · rw [pairComm]
      simp [pack,sorted,cols,pair,g,min_eq_right h,max_eq_left h,nextMark]
  rw [←firstPack,←next]
  unfold canonical
  split <;> rename_i h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (by omega)).symm

set_option maxHeartbeats 0 in
private theorem switches :
    (∀ m x, f m (neg x)=f m x ∧ g m (neg x)=g m x) ∧
    ∀ (v : Bool) m x, (perm v m).val/2=m.val/2 ∧
      (if v=decide (m.val<2) then
         f (perm v m) (sw v x)=f m x ∧ g (perm v m) (sw v x)=g m x
       else f (perm v m) (sw v x)=g m x ∧ g (perm v m) (sw v x)=f m x) := by decide +kernel

theorem key_of_rel {s t : Sig} (H : Rel s t) : rawKey s.m s.x s.y=rawKey t.m t.x t.y := by
  induction H with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | flipX s => simp only [nx,form,(switches.1 _ _).1,(switches.1 _ _).2]
  | flipY s => simp only [ny,form,(switches.1 _ _).1,(switches.1 _ _).2]
  | exchange s =>
      simp only [exch,form]
      rw [pairComm s.m (f s.m s.x),pairComm s.m (g s.m s.x)]
  | columns v s =>
      obtain ⟨m,a⟩ := switches.2 v s.m s.x
      have b := (switches.2 v s.m s.y).2
      by_cases h : v=decide (s.m.val<2)
      · rw [if_pos h] at a b
        simp only [cols,form,a.1,a.2,b.1,b.2,pair,m]
      · rw [if_neg h] at a b
        simp only [cols,form,a.1,a.2,b.1,b.2,pair,m]
        exact min_comm _ _

theorem key_iff_rel (s t : Sig) : rawKey s.m s.x s.y=rawKey t.m t.x t.y ↔ Rel s t :=
  ⟨of_key,key_of_rel⟩

#print axioms key_iff_rel
end ThreePrimeResidual.Physical.Orbit
