import MagicSquareResearch.ThreePrimeCubedContentRemaining
import Mathlib.Data.List.Perm.Subperm

/-! The replay catalogue and geometric enumeration have the same labels. -/
namespace ThreePrimeResidual.CubedContent
open _root_.ThreePrimeResidual.CubedContent.Geometry

private theorem eraseDups_nodup {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  have invariant (as acc : List α) (H : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) as acc).Nodup := by
    induction as generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using H
    | cons a as ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih _ H
      · rename_i h
        apply ih
        refine List.nodup_cons.mpr ⟨?_,H⟩
        intro inAcc
        have present : (acc.any (fun b => a == b)) = true :=
          List.any_eq_true.mpr ⟨a,inAcc,by simp⟩
        simp [present] at h
  exact invariant l [] (by simp)

private theorem layer_nodup (t : ℕ) (m : Fin 4) : (geometricLayer t m).Nodup := by
  unfold geometricLayer
  exact eraseDups_nodup _

private theorem canonical_marker (s : Physical.Orbit.Sig)
    (h : s.m=0 ∨ s.m=2) : (Physical.Orbit.canonical s).m=s.m := by
  rcases s with ⟨m,x,y⟩
  rcases h with h|h
  · change m=0 at h
    subst m
    unfold Physical.Orbit.canonical
    split <;> rfl
  · change m=2 at h
    subst m
    unfold Physical.Orbit.canonical
    split <;> rfl

private theorem encoded_marker (t : ℕ) (s : Physical.Orbit.Sig) (h : s.m=0 ∨ s.m=2) :
    (encodeProfile (sigIndices t s)).1=if s.m=0 then 1000*t else 10*t := by
  rcases s with ⟨m,x,y⟩
  rcases h with h|h
  · change m=0 at h
    subst m
    change 1000*t+100*0+10*0+0=1000*t
    simp
  · change m=2 at h
    subst m
    change 1000*0+100*0+10*t+0=10*t
    simp

private theorem layer_first {t : ℕ} {m : Fin 4} (h : m=0 ∨ m=2) {c : ProfileCode}
    (mem : c ∈ geometricLayer t m) : c.1=if m=0 then 1000*t else 10*t := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  have mark : s.m=m := by
    unfold normalizedSignatures at hs
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hs
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    rfl
  have h' : s.m=0 ∨ s.m=2 := by rw [mark]; exact h
  have K := (canonical_marker s h').trans mark
  have M : (Physical.Orbit.canonical s).m=0 ∨ (Physical.Orbit.canonical s).m=2 := by
    rw [K]; exact h
  simpa only [K] using encoded_marker t _ M

theorem geometric_distinct : geometricCodes.Nodup := by
  have A {c : ProfileCode} (h : c ∈ geometricLayer 1 0) : c.1=1000 := layer_first (.inl rfl) h
  have B {c : ProfileCode} (h : c ∈ geometricLayer 2 0) : c.1=2000 := layer_first (.inl rfl) h
  have C {c : ProfileCode} (h : c ∈ geometricLayer 1 2) : c.1=10 := layer_first (.inr rfl) h
  have D {c : ProfileCode} (h : c ∈ geometricLayer 2 2) : c.1=20 := layer_first (.inr rfl) h
  unfold geometricCodes
  refine (layer_nodup 1 0).append ((layer_nodup 2 0).append
    ((layer_nodup 1 2).append (layer_nodup 2 2) ?_) ?_) ?_
  · apply List.disjoint_left.mpr
    intro c hC hD
    have := C hC
    have := D hD
    omega
  · apply List.disjoint_left.mpr
    intro c hB hCD
    have := B hB
    rcases List.mem_append.mp hCD with hC|hD
    · have := C hC
      omega
    · have := D hD
      omega
  · apply List.disjoint_left.mpr
    intro c hA rest
    have := A hA
    rcases List.mem_append.mp rest with hB|rest
    · have := B hB
      omega
    rcases List.mem_append.mp rest with hC|hD
    · have := C hC
      omega
    · have := D hD
      omega

theorem catalogue_exact : Geometry.geometricCodes.Perm censusCodes := by
  obtain ⟨l,P,S⟩ := geometric_distinct.subperm (fun _ h => geometric_catalogue_mem h)
  have length : l.length=censusCodes.length := P.length_eq.trans
    (Geometry.geometric_count.trans census_count.symm)
  exact (S.eq_of_length length) ▸ P.symm

theorem remainingCodes_geometric {code : ProfileCode} (h : code ∈ remainingCodes) :
    code ∈ Geometry.geometricCodes :=
  catalogue_exact.mem_iff.mpr (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ h)))

#print axioms catalogue_exact
#print axioms remainingCodes_geometric
end ThreePrimeResidual.CubedContent
