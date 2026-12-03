import MagicSquareResearch.ThreePrimeBinaryVectors
import MagicSquareResearch.CollisionCurve

/-! Common one-sided content for the four physical binary triples. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

def Coherent (M : Matrix3) (o : Fin 4) :=
  ∃ s : Fin 4, ∀ k : Fin 3, compatible s (M (retained o k))

def FullOn (M : Matrix3) (o : Fin 4) := ∃ i, ∀ k, M (retained o k) i≠1

private theorem factor (s : Bool) (z : G) (d : Digit) (enlarged : Bool)
    (h : d=1 ∨ d=(if s then 2 else 0)) (full : enlarged=true → d≠1) :
    (side s z)^(if enlarged then 2 else 1) ∣ part z d := by
  cases s <;> cases enlarged <;> fin_cases d <;>
    simp_all [part,side,pow_two]

private theorem common {A : Fin 3 → G} (B : Blocks A) {M : Matrix3} {o : Fin 4}
    (coh : Coherent M o) (enlarge : Fin 3 → Bool) (f : ∀ i, enlarge i=true → ∀ k, M (retained o k) i≠1) :
    ∃ g : G, EFEComposite.Primitive g ∧ Odd (normZ g) ∧
      normZ g=total A*((if enlarge 0 then normZ (A 0) else 1)*
        (if enlarge 1 then normZ (A 1) else 1)*(if enlarge 2 then normZ (A 2) else 1)) ∧
      ∀ k, g∣value A (M (retained o k)) ∨ g∣star (value A (M (retained o k))) := by
  obtain ⟨s,S⟩ := coh
  let n (i : Fin 3) : ℕ := if enlarge i then 2 else 1
  let t (i : Fin 3) := side (axis s i) (A i)^n i
  have E i : normZ (t i)=(normZ (A i))^(n i) := by simp [t,normZ_pow,side_norm]
  refine ⟨t 0*t 1*t 2,primitive_product B _ _,?_,?_,?_⟩
  · rw [normZ_mul,normZ_mul,E,E,E]
    exact (((B.odd 0).pow).mul (B.odd 1).pow).mul (B.odd 2).pow
  · rw [normZ_mul,normZ_mul,E,E,E]
    dsimp [n,total]
    split <;> split <;> split <;> ring
  · intro k
    let v := M (retained o k)
    have aux (w : Vector) (H : oneSide s w) (F : ∀ i, enlarge i=true → w i≠1) :
        t 0*t 1*t 2 ∣ value A w := by
      have L i := factor (axis s i) (A i) (w i) (enlarge i) (H i) (F i)
      exact mul_dvd_mul (mul_dvd_mul (L 0) (L 1)) (L 2)
    rcases S k with H|H
    · exact Or.inl (aux v H (fun i hi => f i hi k))
    · right
      rw [←flip_value]
      apply aux _ H
      intro i hi
      have := f i hi k
      have K : ∀ d : Digit, complement d=1 ↔ d=1 := by decide
      exact fun q => this ((K _).mp q)

theorem no_coherent_full {A : Fin 3 → G} (B : Blocks A) {M : Matrix3} {o : Fin 4}
    (full : FullOn M o) (nz : ∀ j, offset (value A (M j))≠0)
    (layout : let d := fun j => offset (value A (M j)); Layout (d 0) (d 1) (d 2) (d 3)) :
    ¬Coherent M o := by
  intro coh
  obtain ⟨i,F⟩ := full
  obtain ⟨g,pg,og,ng,D⟩ := common B coh (fun l => decide (l=i)) (by
    intro l hl; exact of_decide_eq_true hl ▸ F)
  have N : normZ g=total A*normZ (A i) := by
    fin_cases i <;> simpa using ng
  have pos : 0<total A := mul_pos (mul_pos (by have := B.big 0; omega) (by have := B.big 1; omega))
    (by have := B.big 2; omega)
  have L := layout_common_factor pg og (sq_pos_of_pos pos) ((((B.odd 0).mul (B.odd 1)).mul (B.odd 2)).pow)
    (fun j => value_norm A (M j)) nz layout o D
  rw [N,mul_pow] at L
  have u := B.big i
  have low : 3<(normZ (A i))^2 := by nlinarith
  have contra := mul_lt_mul_of_pos_left low (sq_pos_of_pos pos)
  by_cases h : o.val<2 <;> simp [h] at L <;> nlinarith

/-- If three equal-length Gaussian vectors have sum m of the same length,
one of the three is m. Multiplication by their conjugates avoids division. -/
private theorem antipode {X Y Z : G} {m : ℤ} (hm : m≠0)
    (N : normZ X=m^2) (N' : normZ Y=m^2) (N'' : normZ Z=m^2)
    (H : X+Y+Z=(m:G)) : X=(m:G) ∨ Y=(m:G) ∨ Z=(m:G) := by
  have T {W : G} (n : normZ W=m^2) : W*star W=(m:G)^2 := by
    rw [←Zsqrtd.norm_eq_mul_conj,←normZ_eq,n,Int.cast_pow]
  have C : star X+star Y+star Z=(m:G) := by simpa [star_add] using congrArg star H
  have mne : (m:G)≠0 := by exact_mod_cast hm
  have E : X*Y*Z=(m:G)*(X*Y+X*Z+Y*Z) := by
    apply mul_left_cancel₀ mne
    linear_combination -(X*Y*Z)*C+Y*Z*(T N)+X*Z*(T N')+X*Y*(T N'')
  have P : (X-(m:G))*(Y-(m:G))*(Z-(m:G))=0 := by
    linear_combination E+(m:G)^2*H
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using P

private theorem unweighted {X Y Z g : G} {E : ℤ} (pos : 0<E)
    (N : normZ X=E^2) (N' : normZ Y=E^2) (N'' : normZ Z=E^2)
    (O : Odd X.re) (O' : Odd Y.re) (O'' : Odd Z.re)
    (nz : X.im≠0) (nz' : Y.im≠0) (nz'' : Z.im≠0)
    (D : g∣X) (D' : g∣Y) (D'' : g∣Z) (P : EFEComposite.Primitive g)
    (Gnorm : normZ g=E) (sum : X.im+Y.im+Z.im=0) : False := by
  let m := X.re+Y.re+Z.re
  have H : X+Y+Z=(m:G) := by ext <;> simp_all [m,Zsqrtd.re_add,Zsqrtd.im_add]
  have divides := primitive_norm_dvd_integer P (h:=m) (H ▸ dvd_add (dvd_add D D') D'')
  rw [Gnorm] at divides
  obtain ⟨k,K⟩ := divides
  have coord {W : G} (n : normZ W=E^2) (ne : W.im≠0) : -E<W.re ∧ W.re<E := by
    change W.re^2+W.im^2=E^2 at n
    constructor <;> nlinarith [sq_pos_of_ne_zero ne]
  have A := coord N nz
  have B := coord N' nz'
  have C := coord N'' nz''
  have cap : -3<k ∧ k<3 := by
    constructor
    · by_contra! h
      have := mul_le_mul_of_nonneg_left h pos.le
      dsimp [m] at K; linarith
    · by_contra! h
      have := mul_le_mul_of_nonneg_left h pos.le
      dsimp [m] at K; linarith
  have odd : Odd m := (O.add_odd O').add_odd O''
  have kodd : Odd k := (Int.odd_mul.mp (K ▸ odd)).2
  obtain ⟨u,hu⟩ := kodd
  have sign : k=1 ∨ k= -1 := by omega
  have S : m^2=E^2 := by rcases sign with h|h <;> rw [K,h] <;> ring
  have ne : m≠0 := by intro h; rw [h] at S; nlinarith
  rcases antipode ne (N.trans S.symm) (N'.trans S.symm) (N''.trans S.symm) H with e|e|e
  · exact nz (by rw [e]; rfl)
  · exact nz' (by rw [e]; rfl)
  · exact nz'' (by rw [e]; rfl)

private theorem term {w g : G} {d E : ℤ} (h : |offset w|=|d|) (nw : normZ w=E)
    (odd : Odd E) (D : g∣w ∨ g∣star w) :
    ∃ Z : G, Z.im=d ∧ normZ Z=E^2 ∧ Odd Z.re ∧ g^2∣Z ∧
      ∃ w : G, normZ w=E ∧ PM Z (w^2) := by
  have pick : ∃ v : G, |offset v|=|d| ∧ normZ v=E ∧ g∣v := by
    rcases D with D|D
    · exact ⟨w,h,nw,D⟩
    · exact ⟨star w,by simpa [offset,←star_pow,Zsqrtd.im_star] using h,(normZ_star _).trans nw,D⟩
  obtain ⟨v,V,N,D⟩ := pick
  have n : normZ (v^2)=E^2 := by rw [normZ_pow,N]
  have O : Odd (v^2).re := by
    obtain ⟨k,K⟩ := odd
    refine ⟨k-v.im^2,?_⟩
    change v.re^2+v.im^2=E at N
    simp [sq,Zsqrtd.re_mul]
    linarith
  rcases abs_eq_abs.mp V with e|e
  · exact ⟨v^2,e,n,O,pow_dvd_pow_of_dvd D 2,v,N,Or.inl rfl⟩
  · exact ⟨-(v^2),by simpa [offset,neg_eq_iff_eq_neg] using e,by simpa [normZ] using n,
      by simpa using O,dvd_neg.mpr (pow_dvd_pow_of_dvd D 2),v,N,Or.inr rfl⟩

/-- Every deletion of an edge is frustrated, even when the retained
primitive denominators have no common rational prime. -/
theorem no_coherent_edge {A : Fin 3 → G} (B : Blocks A) {M : Matrix3} {o : Fin 4}
    (edge : 2≤o.val) {x y : ℤ}
    (S : ∀ j, |offset (value A (M j))|=|directions x y j|)
    (nz : ∀ j, offset (value A (M j))≠0) : ¬Coherent M o := by
  intro coh
  obtain ⟨g,pg,og,N,D⟩ := common B coh (fun _ => false) (by simp)
  have N : normZ g=total A := by simpa using N
  let E := (total A)^2
  have pos : 0<total A := mul_pos (mul_pos (by have := B.big 0; omega) (by have := B.big 1; omega))
    (by have := B.big 2; omega)
  have oe : Odd E := (((B.odd 0).mul (B.odd 1)).mul (B.odd 2)).pow
  let d : Fin 3 → ℤ := if o=2 then ![x,-y,-(x-y)] else ![x,y,-(x+y)]
  have ds (k) : |d k|=|directions x y (retained o k)| := by
    fin_cases o <;> fin_cases k <;> simp_all [d,retained,directions] <;> simp only [abs_eq_max_neg] <;> omega
  have rel : d 0+d 1+d 2=0 := by dsimp [d]; split <;> simp [sub_eq_add_neg,add_assoc]
  have K k := term ((S (retained o k)).trans (ds k).symm) (value_norm A _) oe (D k)
  choose Z Zim Zn Zo Zd _usingSquare using K
  have n k : (Z k).im≠0 := by
    intro h
    exact nz (retained o k) (abs_eq_zero.mp (by rw [S,←ds,←Zim,h,abs_zero]))
  apply unweighted (sq_pos_of_pos pos) (Zn 0) (Zn 1) (Zn 2) (Zo 0) (Zo 1) (Zo 2)
    (n 0) (n 1) (n 2) (Zd 0) (Zd 1) (Zd 2) (EFEComposite.primitive_pow pg og 2)
    (by rw [normZ_pow,N])
  simpa only [Zim] using rel

/-- Squaring a rational unit vector supplies a rational half-angle.
If two unit vectors have midpoint 1-X, their orthogonal projections
give squares 1-v² and 1-4v² for the same nonzero half-angle coordinate. -/
private theorem chord {u v y t z w : ℚ} (circle : u^2+v^2=1)
    (Y : y^2+t^2=1) (Z : z^2+w^2=1)
    (R : 2*(u^2-v^2)+y+z=2) (I : 4*u*v+t+w=0)
    (nonzero : u*v≠0) (apart : t≠w) : False := by
  have U := (mul_ne_zero_iff.mp nonzero).1
  have V := (mul_ne_zero_iff.mp nonzero).2
  have zval : z=4*v^2-y := by linarith
  have wval : w= -4*u*v-t := by linarith
  rw [zval,wval] at Z
  have proj : v*y-u*t=2*v := by
    apply mul_left_cancel₀ V
    linear_combination (Y-Z)/8 + 2*v^2*circle
  let c := u*y+v*t
  have C : c^2=1-4*v^2 := by
    dsimp [c]
    linear_combination (y^2+t^2)*circle + Y - (v*y-u*t+2*v)*proj
  have cn : c≠0 := by
    intro h
    apply apart
    change u*y+v*t=0 at h
    linear_combination -I - 2*t*circle + 2*v*h - 2*u*proj
  have hz := MagicSquareCollisionCurve.zero_ordinate (4*v^2) (4*v*u*c) (by
    unfold MagicSquareCollisionCurve.OnCurve
    rw [mul_pow,mul_pow,mul_pow,C,show u^2=1-v^2 by linarith]
    ring)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) V) U) cn) hz

set_option maxHeartbeats 800000 in
private theorem weighted {X Y Z g k : G} {e : ℤ} (pos : 0<e) (od : Odd e)
    (N : normZ X=(e^2)^2) (N' : normZ Y=(e^2)^2) (N'' : normZ Z=(e^2)^2)
    (O : Odd X.re) (O' : Odd Y.re) (O'' : Odd Z.re)
    (nz : X.im≠0) (ny : Y.im≠0) (nz' : Z.im≠0) (sep : |Y.im|≠|Z.im|)
    (D : g∣X) (D' : g∣Y) (D'' : g∣Z) (P : EFEComposite.Primitive g)
    (Gnorm : normZ g=e^2) (sum : X.im+X.im+Y.im+Z.im=0)
    (nk : normZ k=e^2) (sq : PM X (k^2)) : False := by
  let m := X.re+X.re+Y.re+Z.re
  have H : X+X+Y+Z=(m:G) := by ext <;> simp_all [m,Zsqrtd.re_add,Zsqrtd.im_add]
  have divides := primitive_norm_dvd_integer P (h:=m) (H ▸ dvd_add (dvd_add (dvd_add D D) D') D'')
  rw [Gnorm] at divides
  obtain ⟨l,K⟩ := divides
  have mn : m≠0 := (sum_bounds (sq_pos_of_pos pos) N N' N'' O O' O'' sep true sum).1
  have coord {W : G} (n : normZ W=(e^2)^2) (ne : W.im≠0) : -(e^2)<W.re ∧ W.re<e^2 := by
    change W.re^2+W.im^2=(e^2)^2 at n
    constructor <;> nlinarith [sq_pos_of_ne_zero ne]
  have A := coord N nz
  have B := coord N' ny
  have C := coord N'' nz'
  have cap : -4<l ∧ l<4 := by
    constructor
    · by_contra! h
      have := mul_le_mul_of_nonneg_left h (sq_nonneg e)
      dsimp [m] at K; linarith
    · by_contra! h
      have := mul_le_mul_of_nonneg_left h (sq_nonneg e)
      dsimp [m] at K; linarith
  have en : Even m := by
    obtain ⟨i,H⟩ := O'; obtain ⟨j,J⟩ := O''
    exact ⟨X.re+i+j+1,by dsimp [m]; omega⟩
  have el : Even l := by
    by_contra no
    exact (Int.not_even_iff_odd.mpr (od.pow.mul (Int.not_even_iff_odd.mp no))) (K ▸ en)
  have lne : l≠0 := fun h => mn (by simp [K,h])
  obtain ⟨n,hn⟩ := el
  have lm : l=2 ∨ l= -2 := by omega
  have eq {a b c d f g : ℤ} (root : a^2+b^2=e^2)
      (n1 : c^2+d^2=(e^2)^2) (n2 : f^2+g^2=(e^2)^2)
      (re : 2*(a^2-b^2)+c+f=2*e^2) (im : 4*a*b+d+g=0)
      (ab : a*b≠0) (dg : d≠g) : False := by
    have ep : (e:ℚ)≠0 := by exact_mod_cast pos.ne'
    apply chord (u:=(a:ℚ)/e) (v:=(b:ℚ)/e) (y:=(c:ℚ)/e^2) (t:=(d:ℚ)/e^2)
      (z:=(f:ℚ)/e^2) (w:=(g:ℚ)/e^2)
    · field_simp; exact_mod_cast root
    · field_simp; exact_mod_cast (show c^2+d^2=e^4 by linear_combination n1)
    · field_simp; exact_mod_cast (show f^2+g^2=e^4 by linear_combination n2)
    · field_simp; exact_mod_cast re
    · field_simp; rw [mul_zero]; exact_mod_cast im
    · exact mul_ne_zero (div_ne_zero (by exact_mod_cast (mul_ne_zero_iff.mp ab).1) ep)
        (div_ne_zero (by exact_mod_cast (mul_ne_zero_iff.mp ab).2) ep)
    · intro h; exact dg (by exact_mod_cast (div_left_inj' (pow_ne_zero 2 ep)).mp h)
  change k.re^2+k.im^2=e^2 at nk
  change Y.re^2+Y.im^2=(e^2)^2 at N'
  change Z.re^2+Z.im^2=(e^2)^2 at N''
  have apart : Y.im≠Z.im := fun h => sep (congrArg abs h)
  dsimp [m] at K
  rcases sq with Xv|Xv <;> subst X <;> simp [sq,Zsqrtd.re_mul,Zsqrtd.im_mul] at nz sum K
  all_goals rcases lm with L|L <;> rw [L] at K
  · exact eq nk N' N'' (by linarith) (by linarith) (by intro h; apply nz; linarith) apart
  · exact eq (a:=k.im) (b:=k.re) (by linarith) (c:= -Y.re) (d:=Y.im) (by nlinarith)
      (f:= -Z.re) (g:=Z.im) (by nlinarith) (by linarith) (by linarith)
      (by intro h; apply nz; linarith) apart
  · exact eq (a:=k.im) (b:= -k.re) (by nlinarith) N' N'' (by linarith) (by linarith)
      (by intro h; apply nz; linarith) apart
  · exact eq (a:=k.re) (b:= -k.im) (by nlinarith) (c:= -Y.re) (d:=Y.im) (by nlinarith)
      (f:= -Z.re) (g:=Z.im) (by nlinarith) (by linarith) (by linarith)
      (by intro h; apply nz; linarith) apart

theorem no_coherent_corner {A : Fin 3 → G} (B : Blocks A) {M : Matrix3} {o : Fin 4}
    (corner : o.val<2) {x y : ℤ} (S : ∀ j, |offset (value A (M j))|=|directions x y j|)
    (nz : ∀ j, offset (value A (M j))≠0) (inj : Function.Injective fun j => |offset (value A (M j))|) :
    ¬Coherent M o := by
  intro coh
  obtain ⟨g,pg,og,N,D⟩ := common B coh (fun _ => false) (by simp)
  have N : normZ g=total A := by simpa using N
  let E := (total A)^2
  have pos : 0<total A := mul_pos (mul_pos (by have := B.big 0; omega) (by have := B.big 1; omega))
    (by have := B.big 2; omega)
  have ob : Odd (total A) := ((B.odd 0).mul (B.odd 1)).mul (B.odd 2)
  let d : Fin 3 → ℤ := if o=0 then ![y,-(x+y),x-y] else ![x,-(x+y),-(x-y)]
  have ds (k) : |d k|=|directions x y (retained o k)| := by
    fin_cases o <;> fin_cases k <;> simp_all [d,retained,directions] <;> simp only [abs_eq_max_neg] <;> omega
  have rel : d 0+d 0+d 1+d 2=0 := by dsimp [d]; split <;> simp <;> ring
  have K k := term ((S (retained o k)).trans (ds k).symm) (value_norm A _) (show Odd E from ob.pow) (D k)
  choose Z Zi Zn Zo Zd Zw using K
  have n k : (Z k).im≠0 := by
    intro h; exact nz (retained o k) (abs_eq_zero.mp (by rw [S,←ds,←Zi,h,abs_zero]))
  have sep : |(Z 1).im|≠|(Z 2).im| := by
    intro h; rw [Zi,Zi,ds,ds,←S,←S] at h
    have distinct : ∀ o, retained o 1≠retained o 2 := by decide
    exact distinct o (inj h)
  obtain ⟨k,nk,sq⟩ := Zw 0
  exact weighted pos ob (Zn 0) (Zn 1) (Zn 2) (Zo 0) (Zo 1) (Zo 2)
    (n 0) (n 1) (n 2) sep (Zd 0) (Zd 1) (Zd 2) (EFEComposite.primitive_pow pg og 2)
    (by rw [normZ_pow,N]) (by simpa only [Zi] using rel) nk sq

#print axioms no_coherent_corner
#print axioms no_coherent_full
#print axioms no_coherent_edge
end ThreePrimeResidual.Physical.Binary
