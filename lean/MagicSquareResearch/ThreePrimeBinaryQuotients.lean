import MagicSquareResearch.ThreePrimeBinaryNamed
import MagicSquareResearch.ThreePrimeBinaryGrid

/-! Order-free integral quotients on the two full rows. For the two repaired
0101 forms the physical deletions have types 111 and 211, in that order. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

def fullRow (second : Bool) : Fin 3 := if second then 1 else 0
def omitted (n : Fin 28) (second : Bool) : Fin 4 :=
  if second then (if n=14 then 2 else if n=16 then 0 else 1) else (if n=16 then 1 else 3)
def mirror (b : Bool) (v : Vector) : Vector := fun i => if b then v i else complement (v i)

private theorem side_value (A : Fin 3 → G) (v : Vector) (b : Bool) :
    side b (value A v)=value A (mirror b v) := by
  cases b
  · exact (flip_value A v).symm
  · rfl

private theorem form : ∀ n : Fin 28, 14≤n.val → n.val≤17 → ∀ t : Bool, ∃ s : Bool,
    ∀ k : Fin 3, let v := namedDigit n (retained (omitted n t) k)
                 let a := fullRow t
                 let w := mirror (decide (v a=2)) v
                 w a=2 ∧ (w 2=1 ∨ w 2=(if s then 2 else 0)) := by decide +kernel

/-- The selected common Gaussian factor retains the actual orientations of
all three words, including the star in the third block. -/
private theorem full_divisor {A : Fin 3 → G} (B : Blocks A) (n : Fin 28) (lo : 14≤n.val)
    (hi : n.val≤17) (t : Bool) :
    ∃ g : G, EFEComposite.Primitive g ∧ Odd (normZ g) ∧ normZ g=normZ (A (fullRow t))^2*normZ (A 2) ∧
      ∀ k, let j := retained (omitted n t) k
           g ∣ side (decide (namedDigit n j (fullRow t)=2)) (namedWord n A j) := by
  obtain ⟨s,S⟩ := form n lo hi t
  let a := fullRow t
  let g := (A a)^2*side s (A 2)
  have ng : normZ g=(normZ (A a))^2*normZ (A 2) := by simp [g,normZ_mul,normZ_pow,side_norm]
  have cp := (B.cop a 2 (by cases t <;> decide)).pow_left 2
  refine ⟨g,EFEComposite.primitive_mul (EFEComposite.primitive_pow (B.primitive a) (B.odd a) 2)
    (side_primitive (B.primitive 2) s) (by simpa only [normZ_pow,side_norm,Int.natAbs_pow] using cp),
    (by rw [ng]; exact (B.odd a).pow.mul (B.odd 2)),ng,?_⟩
  intro k
  let v := namedDigit n (retained (omitted n t) k)
  let w := mirror (decide (v a=2)) v
  obtain ⟨F,L⟩ := S k
  have third : side s (A 2)∣part (A 2) (w 2) := by
    change w 2=1 ∨ w 2=(if s then 2 else 0) at L
    rcases L with L|L <;> rw [L] <;> cases s <;> simp [part,side,pow_two]
  have full : (A a)^2∣part (A a) (w a) := by change w a=2 at F; rw [F]; rfl
  change g∣side (decide (v a=2)) (value A v)
  rw [side_value]
  change g∣part (A 0) (w 0)*part (A 1) (w 1)*part (A 2) (w 2)
  apply mul_dvd_mul _ third
  cases t
  · exact dvd_mul_of_dvd_left full _
  · exact dvd_mul_of_dvd_right full _

private def target (x y : ℤ) (o : Fin 4) : Fin 3 → ℤ :=
  if o=0 then ![y,-(x+y),x-y]
  else if o=1 then ![x,-(x+y),-(x-y)]
  else if o=2 then ![x,-y,-(x-y)] else ![x,y,-(x+y)]

private theorem target_abs (x y : ℤ) (o : Fin 4) (k : Fin 3) :
    |target x y o k|=|directions x y (retained o k)| := by
  fin_cases o <;> fin_cases k <;> simp [target,retained,directions] <;> simp only [abs_eq_max_neg] <;> omega

/-- Exact oriented square words and their normalized integer quotient. -/
def IsQuotient (n : Fin 28) (A : Fin 3 → G) (x y : ℤ) (t : Bool) (m : ℤ) :=
  let o := omitted n t
  ∃ Z : Fin 3 → G,
    (∀ k, let j := retained o k
          PM (Z k) ((side (decide (namedDigit n j (fullRow t)=2)) (namedWord n A j))^2) ∧
          (Z k).im=target x y o k) ∧
    sum3 (decide (o.val<2)) (Z 0) (Z 1) (Z 2)=
      (((if o.val<2 then 2 else 1)*((normZ (A (fullRow t)))^2*normZ (A 2))^2*m:ℤ):G)

theorem extract {A : Fin 3 → G} (B : Blocks A) (n : Fin 28) (lo : 14≤n.val) (hi : n.val≤17)
    (t : Bool) {x y : ℤ} (S : ∀ j, |offset (namedWord n A j)|=|directions x y j|)
    (nz : ∀ j, offset (namedWord n A j)≠0)
    (inj : Function.Injective fun j => |offset (namedWord n A j)|) :
    ∃ m : ℤ, IsQuotient n A x y t m ∧ m≠0 ∧
      (2≤(omitted n t).val → Odd m) ∧ |m| *(normZ (A (fullRow t)))^2 <
      (if (omitted n t).val<2 then 2 else 3)*(normZ (A (fullRow (!t))))^2 := by
  obtain ⟨g,pg,og,ng,D⟩ := full_divisor B n lo hi t
  let o := omitted n t
  let E := (total A)^2
  let W := namedWord n A
  let z (k : Fin 3) := side (decide (namedDigit n (retained o k) (fullRow t)=2)) (W (retained o k))
  have ep : 0<total A := mul_pos (mul_pos (by have := B.big 0; omega) (by have := B.big 1; omega))
    (by have := B.big 2; omega)
  have oe : Odd E := (((B.odd 0).mul (B.odd 1)).mul (B.odd 2)).pow
  have orient (k : Fin 3) : ∃ Z : G, PM Z ((z k)^2) ∧ Z.im=target x y o k ∧ normZ Z=E^2 ∧
      Odd Z.re ∧ g^2∣Z := by
    have N : normZ (z k)=E := (side_norm ..).trans (value_norm ..)
    have A : |((z k)^2).im|=|target x y o k| := by
      rw [target_abs,←S]
      dsimp only [z,W,side]
      split
      · rfl
      · simp [offset,←star_pow,Zsqrtd.im_star]
    have gn := pow_dvd_pow_of_dvd (D k) 2
    have no := (normZ_pow (z k) 2).trans (congrArg (·^2) N)
    have od : Odd ((z k)^2).re := by
      obtain ⟨l,H⟩ := oe
      refine ⟨l-(z k).im^2,?_⟩
      change (z k).re^2+(z k).im^2=E at N
      simp [sq,Zsqrtd.re_mul]; linarith
    rcases abs_eq_abs.mp A with eq|eq
    · exact ⟨_,Or.inl rfl,eq,no,od,gn⟩
    · refine ⟨-((z k)^2),Or.inr rfl,by simpa [Zsqrtd.im_neg,eq],?_,?_,dvd_neg.mpr gn⟩
      · rwa [normZ_eq,Zsqrtd.norm_neg,←normZ_eq]
      · simpa only [Zsqrtd.re_neg,odd_neg] using od
  choose Z PP Zim Zn Zo Zd using orient
  let b := decide (o.val<2)
  let H := sum3 b (Z 0) (Z 1) (Z 2)
  have rel : H.im=0 := by
    have check (j : Fin 4) : (if j.val<2 then target x y j 0+target x y j 0 else target x y j 0)+
        target x y j 1+target x y j 2=0 := by fin_cases j <;> simp [target] <;> ring
    by_cases small : o.val<2 <;> simpa [H,sum3,b,small,Zsqrtd.im_add,Zim] using check o
  have gn : g^2∣H := by cases h : b <;> simp [H,sum3,h] <;>
    first | exact dvd_add (dvd_add (Zd 0) (Zd 1)) (Zd 2) | exact dvd_add (dvd_add (dvd_add (Zd 0) (Zd 0)) (Zd 1)) (Zd 2)
  have HR : (H.re:G)=H := by ext <;> simp [rel]
  have nn := primitive_norm_dvd_integer (EFEComposite.primitive_pow pg og 2) (HR.symm ▸ gn)
  rw [normZ_pow] at nn
  obtain ⟨k,K⟩ := nn
  have ab (i : Fin 3) : |(Z i).im|=|offset (W (retained o i))| := by rw [Zim,target_abs,S]
  have se : |(Z 1).im|≠|(Z 2).im| := by
    intro eq; rw [ab,ab] at eq
    exact (show ∀ o, retained o 1≠retained o 2 by decide) o (inj eq)
  have nh := (sum_bounds (sq_pos_of_pos ep) (Zn 0) (Zn 1) (Zn 2) (Zo 0) (Zo 1) (Zo 2) se b rel).1
  have cap (i : Fin 3) : -E<(Z i).re ∧ (Z i).re<E := by
    have ni : (Z i).im≠0 := by intro h; exact nz (retained o i) (abs_eq_zero.mp (by rw [←ab,h,abs_zero]))
    have N := Zn i; change (Z i).re^2+(Z i).im^2=E^2 at N
    constructor <;> nlinarith only [N,sq_pos_of_ne_zero ni,sq_pos_of_pos ep]
  have bound : |H.re|<(if o.val<2 then 4 else 3)*E := by
    have a := cap 0; have c := cap 1; have d := cap 2
    by_cases small : o.val<2 <;> simp [H,sum3,b,small,Zsqrtd.re_add,abs_lt] <;> omega
  have parity : (if o.val<2 then Even k else Odd k) := by
    have O := og.pow (n:=2)
    have h0 := Zo 0; have h1 := Zo 1; have h2 := Zo 2
    by_cases small : o.val<2
    · simp only [small,if_true]
      have h : Even H.re := by
        obtain ⟨u,U⟩ := h1; obtain ⟨v,V⟩ := h2
        exact ⟨(Z 0).re+u+v+1,by simp [H,sum3,b,small,Zsqrtd.re_add]; omega⟩
      by_contra no
      exact Int.not_even_iff_odd.mpr (O.mul (Int.not_even_iff_odd.mp no)) (K ▸ h)
    · simp only [small,if_false]
      have h : Odd H.re := by
        obtain ⟨i,X⟩ := h0; obtain ⟨j,Y⟩ := h1; obtain ⟨k,Z'⟩ := h2
        exact ⟨i+j+k+1,by simp [H,sum3,b,small,Zsqrtd.re_add]; omega⟩
      by_contra no
      exact Int.not_even_iff_odd.mpr h (K.symm ▸ (Int.not_odd_iff_even.mp no).mul_left ((normZ g)^2))
  obtain ⟨m,M⟩ : ∃ m : ℤ, k=(if o.val<2 then 2 else 1)*m := by
    by_cases small : o.val<2
    · simp [small] at parity ⊢
      obtain ⟨m,M⟩ := parity
      exact ⟨m,by linarith⟩
    · exact ⟨k,by simp [small]⟩
  have eq : H.re=(if o.val<2 then 2 else 1)*((normZ (A (fullRow t)))^2*normZ (A 2))^2*m := by
    rw [K,M,ng]; ring
  refine ⟨m,⟨Z,fun i => ⟨PP i,Zim i⟩,by rw [←eq]; exact HR.symm⟩,fun h => nh (by rw [eq,h]; ring),?_,?_⟩
  · intro l; have small : ¬o.val<2 := by omega
    simpa [small,M] using parity
  · let P := normZ (A (fullRow t))
    let Q := normZ (A (fullRow (!t)))
    let R := normZ (A 2)
    have p : 0<P := by have := B.big (fullRow t); omega
    have r : 0<R := by have := B.big 2; omega
    have tot : total A=P*Q*R := by
      cases t
      · rfl
      · change normZ (A 0)*normZ (A 1)*normZ (A 2)=normZ (A 1)*normZ (A 0)*normZ (A 2)
        ac_rfl
    change |m| *P^2 < (if o.val<2 then 2 else 3)*Q^2
    change H.re=(if o.val<2 then 2 else 1)*(P^2*R)^2*m at eq
    rw [eq,abs_mul,abs_mul] at bound
    simp only [abs_pow,abs_of_nonneg (mul_nonneg (sq_nonneg P) r.le)] at bound
    change _ < _*(total A)^2 at bound
    rw [tot] at bound
    by_cases small : o.val<2 <;> simp [small] at bound ⊢
    all_goals by_contra! h
    all_goals have J := mul_le_mul_of_nonneg_right h (sq_nonneg (P*R))
    all_goals nlinarith only [J,bound]

/-- The corrected 0101 forms have an odd first multiplier and a product of
absolute value below six, without any comparison between the full block sizes. -/
theorem two_quotients {n : Fin 28} (lo : 14≤n.val) (hi : n.val≤17) {A : Fin 3 → G} (B : Blocks A)
    {x y m : ℤ} (distinct : (grid m x y).Injective2) (fit : Fits (namedWord n A) x y) :
    ∃ x' y' μ h : ℤ, IsQuotient n A x' y' false μ ∧ IsQuotient n A x' y' true h ∧
      μ≠0 ∧ h≠0 ∧ (n≠16 → Odd μ) ∧ (n=14 → Odd h) ∧
      |μ*h|<(if n=14 then 9 else if n=16 then 4 else 6) := by
  obtain ⟨x',y',h0,h1,h2,h3⟩ := MagicNumbers.layout_of_fits fit
  have S (j : Fin 4) : |offset (namedWord n A j)|=|directions x' y' j| := by
    fin_cases j
    · exact (abs_eq_abs.mpr h0).symm
    · exact (abs_eq_abs.mpr h1).symm
    · exact abs_eq_abs.mpr h2
    · exact abs_eq_abs.mpr h3
  obtain ⟨nz,inj⟩ := MagicNumbers.magnitudes_of_fits distinct fit
  obtain ⟨μ,p,mp,op,ub⟩ := extract B n lo hi false S nz inj
  obtain ⟨h,q,mq,oq,lb⟩ := extract B n lo hi true S nz inj
  refine ⟨x',y',μ,h,p,q,mp,mq,fun neq => op (by simp [omitted,neq]),fun eq => oq (by simp [omitted,eq]),?_⟩
  let P := normZ (A 0)
  let Q := normZ (A 1)
  let F : ℤ := if (omitted n false).val<2 then 2 else 3
  let G' : ℤ := if (omitted n true).val<2 then 2 else 3
  change |μ| *P^2<F*Q^2 at ub
  change |h| *Q^2<G'*P^2 at lb
  have fp : 0<F := by dsimp [F]; split <;> decide
  have pp : 0<P := by have := B.big 0; omega
  have qp : 0<Q := by have := B.big 1; omega
  have M := mul_le_mul_of_nonneg_right ub.le (mul_nonneg (abs_nonneg h) (sq_nonneg Q))
  have N := mul_lt_mul_of_pos_left lb (mul_pos fp (sq_pos_of_pos qp))
  have R : |μ*h| *(P*Q)^2 < (F*G')*(P*Q)^2 := by rw [abs_mul]; nlinarith only [M,N]
  have K : F*G'=(if n=14 then 9 else if n=16 then 4 else 6) := by
    fin_cases n <;> simp_all [F,G',omitted]
  rw [←K]
  exact lt_of_mul_lt_mul_right R (sq_nonneg _)

#print axioms two_quotients
end ThreePrimeResidual.Physical.Binary
