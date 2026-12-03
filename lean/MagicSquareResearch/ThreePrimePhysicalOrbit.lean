import MagicSquareResearch.ThreePrimeResidualAuditRaw

/-! Equality of the raw keys is implemented by physical switches. -/
namespace ThreePrimeResidual.Physical.Orbit

open ThreePrimeResidual.Audit

abbrev D := Fin 81
structure Sig where
  m : Fin 4
  x : D
  y : D
  deriving DecidableEq

def perm (corner : Bool) : Fin 4 → Fin 4 :=
  if corner then ![1,0,2,3] else ![0,1,3,2]
def sw (c : Bool) (x : D) : D :=
  ⟨(if c then swapCorner x else swapEdge x)%81,by omega⟩
def neg (x : D) : D := ⟨80-x.val,by omega⟩
def orientD (x : D) : D := min x (neg x)

def cols (c : Bool) (s : Sig) : Sig := ⟨perm c s.m,sw c s.x,sw c s.y⟩
def exch (s : Sig) : Sig := ⟨s.m,s.y,s.x⟩
def nx (s : Sig) : Sig := ⟨s.m,neg s.x,s.y⟩
def ny (s : Sig) : Sig := ⟨s.m,s.x,neg s.y⟩

inductive Rel : Sig → Sig → Prop
  | refl (s) : Rel s s
  | symm {s t} : Rel s t → Rel t s
  | trans {s t u} : Rel s t → Rel t u → Rel s u
  | flipX (s) : Rel s (nx s)
  | flipY (s) : Rel s (ny s)
  | exchange (s) : Rel s (exch s)
  | columns (c s) : Rel s (cols c s)

def sorted (s : Sig) : Sig :=
  let u := orientD s.x
  let v := orientD s.y
  ⟨s.m,min u v,max u v⟩

theorem relSorted (s : Sig) : Rel s (sorted s) := by
  let s1 : Sig := ⟨s.m,orientD s.x,s.y⟩
  let s2 : Sig := ⟨s.m,orientD s.x,orientD s.y⟩
  have a : Rel s s1 := by
    rcases le_total s.x (neg s.x) with h|h
    · simpa only [s1,orientD,min_eq_left h] using Rel.refl s
    · simpa only [s1,orientD,min_eq_right h,nx] using Rel.flipX s
  have b : Rel s1 s2 := by
    rcases le_total s.y (neg s.y) with h|h
    · simpa only [s2,s1,orientD,min_eq_left h] using Rel.refl s1
    · simpa only [s2,s1,orientD,min_eq_right h,ny] using Rel.flipY s1
  apply (a.trans b).trans
  rcases le_total (orientD s.x) (orientD s.y) with h|h
  · simpa only [sorted,min_eq_left h,max_eq_right h,s2] using Rel.refl s2
  · simpa only [sorted,min_eq_right h,max_eq_left h,s2,exch] using Rel.exchange s2

def moved (s : Sig) := match s.m.val with
  | 1 => cols true s
  | 3 => cols false s
  | _ => s

private theorem relMove (s : Sig) : Rel s (moved s) := by
  rcases s with ⟨m,x,y⟩
  fin_cases m
  · exact .refl _
  · exact .columns true _
  · exact .refl _
  · exact .columns false _

def pack (s : Sig) := 41*(41*(s.m.val/2)+s.x.val)+s.y.val
def first (s : Sig) := sorted (moved s)
def second (s : Sig) := sorted (cols (decide (2≤s.m.val)) (first s))
def canonical (s : Sig) := if pack (first s) ≤ pack (second s) then first s else second s

private theorem relCanon (s : Sig) : Rel s (canonical s) := by
  have a : Rel s (first s) := (relMove s).trans (relSorted _)
  unfold canonical
  split
  · exact a
  · exact (a.trans (.columns _ _)).trans (relSorted _)

set_option maxHeartbeats 0 in
theorem unary : (∀ (c : Bool) (x : D), (sw c x).val=if c then swapCorner x else swapEdge x) ∧
    (∀ (x : D), (orientD x).val=orient x ∧ (orientD x).val≤40) ∧
    (∀ (x : D) (j : Fin 4), digit (neg x) j=2-digit x j) ∧
    (∀ (c : Bool) (x : D) (j : Fin 4), digit (sw c x) j=digit x (perm c j)) ∧
    (∀ (c : Bool) (j : Fin 4), perm c (perm c j)=j) := by decide +kernel

private theorem init (s : Sig) : ((first s).x.val,(first s).y.val) = initialRows s.m s.x s.y ∧
    (first s).m.val=2*(s.m.val/2) := by
  rcases s with ⟨m,x,y⟩
  fin_cases m <;> simp [first,moved,sorted,cols,perm,initialRows,unary.1,unary.2.1]

private theorem sortedBounds (s : Sig) : (sorted s).x.val≤(sorted s).y.val ∧ (sorted s).y.val≤40 := by
  dsimp only [sorted]
  exact ⟨(min_le_left ..).trans (le_max_left ..),max_le (unary.2.1 _).2 (unary.2.1 _).2⟩

private theorem secondMark (s : Sig) : (second s).m.val=2*(s.m.val/2) := by
  rcases s with ⟨m,x,y⟩
  fin_cases m <;> simp [second,first,sorted,moved,cols,perm]

theorem enc (s : Sig) : pack (canonical s)=rawKey s.m s.x s.y := by
  have Mi := (init s).2
  have Ms := secondMark s
  have bound := sortedBounds (moved s)
  change (first s).x.val≤(first s).y.val ∧ (first s).y.val≤40 at bound
  have O (a : ℕ) (h : a≤40) : orient a=a := min_eq_left (by omega)
  have f := (init s).1
  unfold rawKey
  rw [←f]
  change pack (canonical s) = min
    (41*(41*(s.m.val/2)+min (orient (first s).x) (orient (first s).y))+
      max (orient (first s).x) (orient (first s).y))
    (let sc := if s.m.val/2=0 then swapEdge else swapCorner
     41*(41*(s.m.val/2)+min (orient (sc (first s).x)) (orient (sc (first s).y)))+
       max (orient (sc (first s).x)) (orient (sc (first s).y)))
  have F : pack (first s)=41*(41*(s.m.val/2)+(first s).x.val)+(first s).y.val := by
    simp [pack,Mi]
  have S : pack (second s) =
      let sc := if s.m.val/2=0 then swapEdge else swapCorner
      41*(41*(s.m.val/2)+min (orient (sc (first s).x)) (orient (sc (first s).y)))+
        max (orient (sc (first s).x)) (orient (sc (first s).y)) := by
    unfold pack
    rw [Ms]
    by_cases h : s.m.val/2=0
    · have h' : ¬2≤s.m.val := by omega
      simp [second,sorted,cols,h,h',unary.1,unary.2.1]
    · have h' : 2≤s.m.val := by omega
      simp [second,sorted,cols,h,h',unary.1,unary.2.1]
  rw [O _ (bound.1.trans bound.2),O _ bound.2,min_eq_left bound.1,max_eq_right bound.1,←F,←S]
  unfold canonical
  split <;> rename_i h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (by omega)).symm

private theorem canonicalBounds (s : Sig) :
    (canonical s).m.val=2*(s.m.val/2) ∧ (canonical s).x.val≤40 ∧ (canonical s).y.val≤40 := by
  unfold canonical
  split
  · have H := sortedBounds (moved s)
    exact ⟨(init s).2,H.1.trans H.2,H.2⟩
  · have H := sortedBounds (cols (decide (2≤s.m.val)) (first s))
    exact ⟨secondMark s,H.1.trans H.2,H.2⟩

/-- Two equal catalogue keys differ only by the two independent lower-row
switches, exchange of those rows and exchanges within corner or edge pairs. -/
theorem of_key {s t : Sig} (h : rawKey s.m s.x s.y=rawKey t.m t.x t.y) : Rel s t := by
  have eq := (enc s).trans (h.trans (enc t).symm)
  obtain ⟨sm,sx,sy⟩ := canonicalBounds s
  obtain ⟨tm,tx,ty⟩ := canonicalBounds t
  unfold pack at eq
  have E : canonical s=canonical t := by
    have m : (canonical s).m=(canonical t).m := Fin.ext (by omega)
    have x : (canonical s).x=(canonical t).x := Fin.ext (by omega)
    have y : (canonical s).y=(canonical t).y := Fin.ext (by omega)
    cases A : canonical s
    cases B : canonical t
    simp_all
  exact (relCanon s).trans (E ▸ (relCanon t).symm)

#print axioms of_key
end ThreePrimeResidual.Physical.Orbit
