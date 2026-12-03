import MagicSquareResearch.ThreePrimeBinaryComparison

/-! The two 111 quotients determine one another modulo sixteen. -/
namespace ThreePrimeResidual.Physical.Binary

private def Res (z : G) (v : ZMod 16) := (z.re:ZMod 16)=v ∧ (4:ℤ)∣z.im

private theorem Res.add {z w : G} {v u : ZMod 16} (A : Res z v) (B : Res w u) : Res (z+w) (v+u) :=
  ⟨by simp [Zsqrtd.re_add,A.1,B.1],dvd_add A.2 B.2⟩
private theorem Res.sub {z w : G} {v u : ZMod 16} (A : Res z v) (B : Res w u) : Res (z-w) (v-u) :=
  ⟨by simp [Zsqrtd.re_sub,A.1,B.1],dvd_sub A.2 B.2⟩
private theorem Res.mul {z w : G} {v u : ZMod 16} (A : Res z v) (B : Res w u) : Res (z*w) (v*u) := by
  obtain ⟨a,E⟩ := A.2; obtain ⟨b,F⟩ := B.2
  constructor
  · simp [Zsqrtd.re_mul,E,F,A.1,B.1]; ring_nf; rw [show (16:ZMod 16)=0 by decide,mul_zero]
  · exact dvd_add (dvd_mul_of_dvd_right B.2 _) (dvd_mul_of_dvd_left A.2 _)
private theorem Res.conj {z : G} {v : ZMod 16} (A : Res z v) : Res (star z) v :=
  ⟨A.1,dvd_neg.mpr A.2⟩
private theorem intRes (i : ℤ) : Res (i:G) i := ⟨rfl,dvd_zero _⟩
private theorem Res.eqn {z w : G} {v u : ZMod 16} (A : Res z v) (B : Res w u) (E : z=w) : v=u :=
  A.1.symm.trans ((congrArg (fun z : G => (z.re:ZMod 16)) E).trans B.1)

private def res (b : Bool) : ZMod 16 := if b then 9 else 1

private theorem fourth (z : G) (odd : Odd (normZ z)) :
    ∃ b, Res (z^4) (res b) ∧ Res ((normZ z:G)^2) (res b) := by
  obtain ⟨k,K⟩ := odd
  change z.re^2+z.im^2=2*k+1 at K
  have H := congrArg (fun z : ℤ => (z:ZMod 16)) K
  push_cast at H
  have table : ∀ a b k : ZMod 16, a^2+b^2=2*k+1 → ∃ t : Bool,
      (a^2-b^2)^2-(2*a*b)^2=res t ∧ (a^2+b^2)^2=res t := by decide +kernel
  obtain ⟨b,X,N⟩ := table _ _ _ H
  refine ⟨b,?_,?_⟩
  · rw [show z^4=(z*z)*(z*z) by ring]
    constructor
    · simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_negOfNat]
      convert X using 1 <;> ring
    · refine ⟨z.re*z.im*(z.re^2-z.im^2),?_⟩
      simp only [Zsqrtd.im_mul,Zsqrtd.re_mul]; ring
  · rw [←Int.cast_pow]
    change (((normZ z)^2:ℤ):ZMod 16)=res b ∧ (4:ℤ)∣0
    exact ⟨by simpa only [normZ,Int.cast_add,Int.cast_pow] using N,dvd_zero _⟩

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 0 in
private theorem multipliers (a b c d μ h : ℤ) (i j k : Bool) (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1)
    (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1) (nz : μ≠0 ∧ h≠0) (bound : |μ*h|<9)
    (E : (c:ZMod 16)*res j*res k-a*res j*res k-b*res j*res k=μ*res k*res i)
    (F : (d:ZMod 16)*res i*res k+a*res i*res k-b*res i*res k=h*res k*res j) :
    μ=c-a-b ∧ h=d+a-b := by
  have bp : 0 < |μ| ∧ 0 < |h| := ⟨abs_pos.mpr nz.1,abs_pos.mpr nz.2⟩
  have ub := bound
  rw [abs_mul] at ub
  have bounds : |μ|≤8 ∧ |h|≤8 := by
    constructor
    · have := mul_le_mul_of_nonneg_left (show 1≤ |h| by omega) (abs_nonneg μ); omega
    · have := mul_le_mul_of_nonneg_right (show 1≤ |μ| by omega) (abs_nonneg h); omega
  let val (n : Fin 17) := (n.val:ℤ)-8
  have lift (z : ℤ) (L : |z|≤8) : ∃ t, z=val t := by
    have H := abs_le.mp L
    exact ⟨⟨(z+8).toNat,by omega⟩,by dsimp [val]; omega⟩
  have sgn (x : ℤ) (s : x=1 ∨ x= -1) : ∃ t, x=signI t := by
    rcases s with rfl|rfl; exact ⟨false,rfl⟩; exact ⟨true,rfl⟩
  have tab : ∀ (u v : Fin 17) (a' b' c' d' i j k : Bool),
      let a := signI a'; let b := signI b'; let c := signI c'; let d := signI d'
      let μ := val u; let h := val v
      (μ≠0 ∧ h≠0 ∧ |μ*h|<9 ∧
      (c:ZMod 16)*res j*res k-a*res j*res k-b*res j*res k=μ*res k*res i ∧
      (d:ZMod 16)*res i*res k+a*res i*res k-b*res i*res k=h*res k*res j) →
      μ=c-a-b ∧ h=d+a-b := by intro u; fin_cases u <;> decide +kernel
  obtain ⟨a',rfl⟩ := sgn _ sa; obtain ⟨b',rfl⟩ := sgn _ sb
  obtain ⟨c',rfl⟩ := sgn _ sc; obtain ⟨d',rfl⟩ := sgn _ sd
  obtain ⟨u,rfl⟩ := lift _ bounds.1; obtain ⟨v,rfl⟩ := lift _ bounds.2
  exact tab u v a' b' c' d' i j k ⟨nz.1,nz.2,bound,E,F⟩

theorem corner_residues {A : Fin 3 → G} (B : Blocks A) {a b c d μ h : ℤ}
    (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1)
    (nz : μ≠0 ∧ h≠0) (bound : |μ*h|<9)
    (E : let P := (A 0)^4; let Q := (A 1)^4; let R := (A 2)^4; let S := (normZ (A 2):G)^2
         (c:G)*star Q*R-(a:G)*Q*S-(b:G)*Q*R=(μ:G)*S*star P)
    (F : let P := (A 0)^4; let Q := (A 1)^4; let R := (A 2)^4; let S := (normZ (A 2):G)^2
         (d:G)*star P*R+(a:G)*P*S-(b:G)*P*R=(h:G)*S*star Q) : μ=c-a-b ∧ h=d+a-b := by
  obtain ⟨i,P,_⟩ := fourth _ (B.odd 0); obtain ⟨j,Q,_⟩ := fourth _ (B.odd 1)
  obtain ⟨k,R,S⟩ := fourth _ (B.odd 2)
  apply multipliers a b c d μ h i j k sa sb sc sd nz bound
  · exact (((((intRes c).mul Q.conj).mul R).sub (((intRes a).mul Q).mul S)).sub
      (((intRes b).mul Q).mul R)).eqn (((intRes μ).mul S).mul P.conj) E
  · exact (((((intRes d).mul P.conj).mul R).add (((intRes a).mul P).mul S)).sub
      (((intRes b).mul P).mul R)).eqn (((intRes h).mul S).mul Q.conj) F

#print axioms corner_residues
end ThreePrimeResidual.Physical.Binary
