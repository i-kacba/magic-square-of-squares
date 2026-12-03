import MagicSquareResearch.ThreePrimePhysicalCatalogue
import MagicSquareResearch.ThreePrimePhysicalOrbit
import MagicSquareResearch.ThreePrimeResidualAuditReduction

/-! Transport actual Gaussian words from their raw signature to the pinned class name. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter Orbit

def orientedWord (s : Sig) (a b c : G) (j : Fin 4) :=
  word a b c (if j=s.m then 1 else 0) (Audit.digit s.x j) (Audit.digit s.y j)

def Fits (w : Fin 4 → G) (x y : ℤ) :=
  SamePair |offset (w 0)| |offset (w 1)| |x| |y| ∧
  SamePair |offset (w 2)| |offset (w 3)| |x+y| |x-y|

def Realized (s : Sig) (p q r : ℕ) (x y : ℤ) := ∃ a b c : G,
  normZ a=p ∧ SamePair (normZ b) (normZ c) q r ∧ Fits (orientedWord s a b c) x y

private theorem swapPair {a b x y : ℤ} (h : SamePair a b x y) : SamePair b a x y := by
  rcases h with ⟨A,B⟩|⟨A,B⟩
  · exact Or.inr ⟨B,A⟩
  · exact Or.inl ⟨B,A⟩

private theorem blockNeg (z : G) {n : ℕ} (h : n≤2) : block (star z) 2 (2-n)=block z 2 n := by
  simp [block,show 2-(2-n)=n by omega,mul_comm]

private theorem digitBound (x j : ℕ) : Audit.digit x j≤2 := by unfold Audit.digit; omega

private theorem orientedNeg (s : Sig) (a b c : G) :
    orientedWord (nx s) a (star b) c=orientedWord s a b c ∧
    orientedWord (ny s) a b (star c)=orientedWord s a b c := by
  constructor <;> funext j <;> simp only [orientedWord,nx,ny,word,unary.2.2.1,blockNeg _ (digitBound _ _)] <;> rfl

private theorem orientedCols (v : Bool) (s : Sig) (a b c : G) :
    orientedWord (cols v s) a b c=fun j => orientedWord s a b c (perm v j) := by
  funext j
  have E : j=perm v s.m ↔ perm v j=s.m := by
    constructor
    · intro H; rw [H,unary.2.2.2.2]
    · intro H; rw [←H,unary.2.2.2.2]
  simp only [orientedWord,cols,unary.2.2.2.1,E]

private theorem rnx {s : Sig} {p q r : ℕ} {x y : ℤ} (h : Realized s p q r x y) :
    Realized (nx s) p q r x y := by
  obtain ⟨a,b,c,na,ns,hf⟩ := h
  exact ⟨a,star b,c,na,by rwa [normZ_star],by rwa [(orientedNeg s a b c).1]⟩

private theorem rny {s : Sig} {p q r : ℕ} {x y : ℤ} (h : Realized s p q r x y) :
    Realized (ny s) p q r x y := by
  obtain ⟨a,b,c,na,ns,hf⟩ := h
  exact ⟨a,b,star c,na,by rwa [normZ_star],by rwa [(orientedNeg s a b c).2]⟩

private theorem rexch {s : Sig} {p q r : ℕ} {x y : ℤ} (h : Realized s p q r x y) :
    Realized (exch s) p q r x y := by
  obtain ⟨a,b,c,na,ns,hf⟩ := h
  have e : orientedWord (exch s) a c b=orientedWord s a b c := by
    funext j; dsimp [orientedWord,exch,word]; ac_rfl
  exact ⟨a,c,b,na,swapPair ns,by rwa [e]⟩

private theorem rcols {s : Sig} {p q r : ℕ} {x y : ℤ} (v : Bool) (h : Realized s p q r x y) :
    Realized (cols v s) p q r x y := by
  obtain ⟨a,b,c,na,ns,hf⟩ := h
  refine ⟨a,b,c,na,ns,?_⟩
  rw [orientedCols]
  cases v
  · exact ⟨hf.1,swapPair hf.2⟩
  · exact ⟨swapPair hf.1,hf.2⟩

private theorem transport {s t : Sig} (H : Rel s t) (p q r : ℕ) (x y : ℤ) :
    Realized s p q r x y ↔ Realized t p q r x y := by
  have n : ∀ z : D, Orbit.neg (Orbit.neg z)=z := by decide
  have c : ∀ (v : Bool) (z : D), sw v (sw v z)=z := by decide +kernel
  induction H with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | flipX s => exact ⟨rnx (s:=s),fun h => by simpa only [nx,n] using rnx (s:=nx s) h⟩
  | flipY s => exact ⟨rny (s:=s),fun h => by simpa only [ny,n] using rny (s:=ny s) h⟩
  | exchange s => exact ⟨rexch (s:=s),fun h => rexch (s:=exch s) h⟩
  | columns v s => exact ⟨rcols (s:=s) v,fun h => by simpa only [cols,c,unary.2.2.2.2] using rcols (s:=cols v s) v h⟩

def rowOfName (name : String) (i : Fin 3) : D :=
  let v : Fin 4 → ℕ := fun j => (Audit.namedWeights name i j+1).toNat
  ⟨(27*v 0+9*v 1+3*v 2+v 3)%81,by omega⟩

def sigOfName (name : String) : Sig :=
  ⟨if Audit.namedWeights name 0 0 = -1 then 0 else 2,rowOfName name 1,rowOfName name 2⟩

private def reads (e : ℕ × String) : Bool :=
  let s := sigOfName e.2
  decide (Audit.rawKey s.m s.x s.y=e.1 ∧ ∀ j : Fin 4,
    Audit.namedWeights e.2 0 j=(if j=s.m then (-1:ℤ) else -2) ∧
    Audit.namedWeights e.2 1 j=(Audit.digit s.x j:ℤ)-1 ∧ Audit.namedWeights e.2 2 j=(Audit.digit s.y j:ℤ)-1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : Audit.catalogue.all reads=true := by decide +kernel

private theorem info {k : ℕ} {name : String} (h : (k,name)∈Audit.catalogue) :
    let s := sigOfName name
    Audit.rawKey s.m s.x s.y=k ∧ ∀ j : Fin 4,
      Audit.namedWeights name 0 j=(if j=s.m then (-1:ℤ) else -2) ∧
      Audit.namedWeights name 1 j=(Audit.digit s.x j:ℤ)-1 ∧ Audit.namedWeights name 2 j=(Audit.digit s.y j:ℤ)-1 := by
  have hR : reads (k,name)=true := List.all_eq_true.mp table (k,name) h
  dsimp only [reads] at hR
  exact of_decide_eq_true hR

private theorem nameWords {k : ℕ} {name : String} (h : (k,name)∈Audit.catalogue)
    (a b c : G) : Audit.namedWord name a b c=orientedWord (sigOfName name) a b c := by
  have K := info h
  funext j
  obtain ⟨P,Q,R⟩ := K.2 j
  have identity (z : G) (n v : ℕ) (lo : v≤2*n) : factor z (n:ℤ) ((v:ℤ)-n)=block z (2*n) v := by
    have J : ((n:ℤ)-(v-n)).toNat=2*n-v := by omega
    simp [factor,block,J]
  have low (z : G) (v : ℕ) (H : v ≤ 2) : factor z 1 ((v:ℤ)-1)=block z 2 v := by
    simpa using identity z 1 v H
  unfold Audit.namedWord orientedWord word
  rw [P,Q,R,low b (Audit.digit (sigOfName name).x j) (digitBound _ _),low c (Audit.digit (sigOfName name).y j) (digitBound _ _)]
  split <;> rfl

theorem intermediate_named {p q r : ℕ} {x y : ℤ} (I : Intermediate p q r x y) :
    ∃ (name : String) (a b c : G),
      (Audit.rawKey I.m (code I.M.Q) (code I.M.R),name)∈Audit.catalogue ∧
      normZ a=p ∧ SamePair (normZ b) (normZ c) q r ∧ Fits (Audit.namedWord name a b c) x y := by
  let s : Sig := ⟨I.m,code I.M.Q,code I.M.R⟩
  have E : orientedWord s I.a I.b I.c=I.M.col I.a I.b I.c := by
    funext j
    simp only [orientedWord,s,code_digit,Rows.col,I.firstRow]
    split <;> rfl
  have fit : Fits (I.M.col I.a I.b I.c) x y :=
    ⟨Or.inl ⟨(I.aligned 0).symm,(I.aligned 1).symm⟩,Or.inl ⟨(I.aligned 2).symm,(I.aligned 3).symm⟩⟩
  have real : Realized s p q r x y := ⟨I.a,I.b,I.c,I.ha,Or.inl ⟨I.hb,I.hc⟩,E ▸ fit⟩
  obtain ⟨⟨k,name⟩,member,e⟩ := List.mem_map.mp I.listed
  have K := (info member).1
  obtain ⟨a,b,c,ha,ns,hf⟩ := (transport (of_key (s:=s) (t:=sigOfName name) (e.symm.trans K.symm)) p q r x y).mp real
  exact ⟨name,a,b,c,e ▸ member,ha,ns,(nameWords member a b c) ▸ hf⟩

#print axioms intermediate_named

end ThreePrimeResidual.Physical
