import MagicSquareResearch.ThreePrimeBinaryComparison

/-! The two mod-eight congruences keep the column signs correlated. -/
namespace ThreePrimeResidual.Physical.Binary

def AtEight (z : G) (v : ℤ) := (z.re : ZMod 8)=(v : ZMod 8) ∧ (z.im : ZMod 8)=0

theorem AtEight.add {a b : G} {x y : ℤ} (A : AtEight a x) (B : AtEight b y) : AtEight (a+b) (x+y) := by
  obtain ⟨p,q⟩ := A; obtain ⟨r,s⟩ := B
  simp [AtEight,Zsqrtd.re_add,Zsqrtd.im_add,p,q,r,s]

theorem AtEight.mul {a b : G} {x y : ℤ} (A : AtEight a x) (B : AtEight b y) : AtEight (a*b) (x*y) := by
  obtain ⟨p,q⟩ := A; obtain ⟨r,s⟩ := B
  simp [AtEight,Zsqrtd.re_mul,Zsqrtd.im_mul,p,q,r,s]

theorem AtEight.starred {a : G} {x : ℤ} (A : AtEight a x) : AtEight (star a) x := by
  obtain ⟨p,q⟩ := A; simp [AtEight,Zsqrtd.re_star,Zsqrtd.im_star,p,q]

theorem AtEight.cast' (z : ℤ) : AtEight (z:G) z := by simp [AtEight]

private theorem AtEight.eqn {a b : G} {x y : ℤ} (A : AtEight a x) (B : AtEight b y) (H : a=b) :
    x%8=y%8 := by
  have E := A.1.symm.trans ((congrArg (fun z : G => (z.re:ZMod 8)) H).trans B.1)
  exact (ZMod.intCast_eq_intCast_iff x y 8).mp E

theorem fourth_eight (z : G) (odd : Odd (normZ z)) : AtEight (z^4) 1 ∧ AtEight ((normZ z:G)^2) 1 := by
  obtain ⟨k,K⟩ := odd
  change z.re^2+z.im^2=2*k+1 at K
  have J := congrArg (fun u : ℤ => (u:ZMod 8)) K
  push_cast at J
  have table : ∀ a b k : ZMod 8, a^2+b^2=2*k+1 →
    (a*a-b*b)^2-(2*a*b)^2=1 ∧ 2*(a*a-b*b)*(2*a*b)=0 ∧ (a^2+b^2)^2=1 := by decide +kernel
  obtain ⟨X,Y,N⟩ := table _ _ _ J
  constructor
  · rw [show z^4=(z*z)*(z*z) by ring]
    unfold AtEight
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one]
    constructor
    · convert X using 1 <;> ring
    · convert Y using 1 <;> ring
  · rw [←Int.cast_pow]
    change (((normZ z)^2:ℤ):ZMod 8)=1 ∧ ((0:ℤ):ZMod 8)=0
    exact ⟨by simpa only [normZ,Int.cast_add,Int.cast_pow] using N,rfl⟩

/-- Two correlated alignments force the absolute multipliers to be one and two.
The alternative is exactly the exchange of the two equations. -/
theorem edge_sign_cases {P Q R S : G} (p8 : AtEight P 1) (q8 : AtEight Q 1) (r8 : AtEight R 1) (s8 : AtEight S 1)
    {a b c d μ h : ℤ} (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1)
    (low : 0 < |μ*h|) (ub : |μ*h|<4)
    (E : (2*a:G)*Q*R+(c:G)*star Q*S+(d:G)*star Q*R=(2*μ:G)*S*star P)
    (F : (2*b:G)*P*star R+(-c:G)*star P*S+(d:G)*star P*star R=(2*h:G)*S*star Q) :
    (μ=a ∧ d= -c ∧ b= -c ∧ (h=2 ∨ h= -2)) ∨
    (h=b ∧ d=c ∧ a=c ∧ (μ=2 ∨ μ= -2)) := by
  have cast (i j : ℤ) : AtEight ((i:G)*j) (i*j) := (AtEight.cast' i).mul (AtEight.cast' j)
  have e := AtEight.eqn (((((cast 2 a).mul q8).mul r8).add (((AtEight.cast' c).mul q8.starred).mul s8)).add
    (((AtEight.cast' d).mul q8.starred).mul r8)) (((cast 2 μ).mul s8).mul p8.starred) E
  have f := AtEight.eqn (((((cast 2 b).mul p8).mul r8.starred).add (((AtEight.cast' (-c)).mul p8.starred).mul s8)).add
    (((AtEight.cast' d).mul p8.starred).mul r8.starred)) (((cast 2 h).mul s8).mul q8.starred) F
  simp only [mul_one] at e f
  have pos : 0 < |μ| ∧ 0 < |h| := by rw [abs_mul] at low; exact ⟨abs_pos.mpr (fun z => by simp [z] at low),abs_pos.mpr (fun z => by simp [z] at low)⟩
  rw [abs_mul] at ub
  have bounds : |μ|≤3 ∧ |h|≤3 := by
    constructor
    · have := mul_le_mul_of_nonneg_left (show 1≤ |h| by omega) (abs_nonneg μ); omega
    · have := mul_le_mul_of_nonneg_right (show 1≤ |μ| by omega) (abs_nonneg h); omega
  have sgn (x : ℤ) (s : x=1 ∨ x= -1) : ∃ t, x=signI t := by
    rcases s with rfl|rfl; exact ⟨false,rfl⟩; exact ⟨true,rfl⟩
  let v (k : Fin 7) := (k.val:ℤ)-3
  have within (i : ℤ) (w : |i|≤3) : ∃ k, i=v k := by
    have H := abs_le.mp w
    refine ⟨⟨(i+3).toNat,by omega⟩,?_⟩
    dsimp [v]; omega
  have table : ∀ (u v' : Fin 7) (i j k l : Bool),
      let a := signI i; let b := signI j; let c := signI k; let d := signI l
      let μ := v u; let h := v v'
      (2*a+c+d)%8=(2*μ)%8 → (2*b-c+d)%8=(2*h)%8 → 0 < |μ*h| → |μ*h|<4 →
      (μ=a ∧ d= -c ∧ b= -c ∧ (h=2 ∨ h= -2)) ∨ (h=b ∧ d=c ∧ a=c ∧ (μ=2 ∨ μ= -2)) := by decide +kernel
  obtain ⟨i,rfl⟩ := sgn _ sa; obtain ⟨j,rfl⟩ := sgn _ sb
  obtain ⟨k,rfl⟩ := sgn _ sc; obtain ⟨l,rfl⟩ := sgn _ sd
  obtain ⟨u,rfl⟩ := within _ bounds.1; obtain ⟨w,rfl⟩ := within _ bounds.2
  exact table u w i j k l e (by simpa only [sub_eq_add_neg] using f) low (by rwa [abs_mul])
#print axioms edge_sign_cases
end ThreePrimeResidual.Physical.Binary
