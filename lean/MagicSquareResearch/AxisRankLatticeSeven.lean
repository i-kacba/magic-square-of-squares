import MagicSquareResearch.AxisRankLatticeThreeBounds

/-! The strict seven-times-minimum lattice bound for the transverse axis and a sharp equality model. -/
namespace MagicSquareAxisRankLattice.Seven
abbrev V := ℤ × ℤ
def Box (z : V) : Prop :=
  |z.1| ≤ 2 ∧ |z.2| ≤ 2 ∧ |z.1+z.2| ≤ 3

open Lean Elab Term in
elab "threeBounds%" field:ident : term => do
  let name := mkPrivateNameCore `MagicSquareResearch.AxisRankLatticeThreeBounds (`MagicSquareAxisRankLattice ++ field.getId)
  unless (← getEnv).contains name do throwError "missing lattice lemma {name}"
  return mkConst name

private noncomputable abbrev pair := threeBounds% pairing
private abbrev primitiveBasis := threeBounds% primitive_basis
private abbrev shift := threeBounds% pairing_shift

private theorem expandQ (A B C : ℝ) (u v : V) (x y : ℤ) :
    sqNorm A B C (x • u + y • v) =
      (x:ℝ)^2*sqNorm A B C u + 2*x*y*pair A B C u v + (y:ℝ)^2*sqNorm A B C v := by
  change A*((x*u.1+y*v.1:ℤ):ℝ)^2+B*((x*u.1+y*v.1:ℤ):ℝ)*((x*u.2+y*v.2:ℤ):ℝ)+
    C*((x*u.2+y*v.2:ℤ):ℝ)^2 = _
  have formula (s t : V) : pair A B C s t = A*(s.1:ℝ)*(t.1:ℝ)+B/2*((s.1:ℝ)*(t.2:ℝ)+(s.2:ℝ)*(t.1:ℝ))+C*(s.2:ℝ)*(t.2:ℝ) := rfl
  simp only [threeBounds% sqNorm_formula, formula]
  push_cast
  ring

private theorem in_box {a b c L M ε : ℝ} (pos : 0 < L-2*ε) (ep : 0 < ε)
    (margin : M < 7*(L-2*ε)) (la : L ≤ a) (lc : L ≤ c)
    (near : a-ε ≤ c) (hb : 0 ≤ b) (ba : b ≤ a) (x y : ℤ)
    (short : a*(x:ℝ)^2+b*x*y+c*(y:ℝ)^2 ≤ M) : Box (x,y) := by
  let n : ℤ := x^2-|x| * |y|+y^2
  have E : (n:ℝ) = (x:ℝ)^2-|(x:ℝ)| * |(y:ℝ)|+(y:ℝ)^2 := by simp [n]
  have xy : -(a*(|(x:ℝ)| * |(y:ℝ)|)) ≤ b*x*y := by
    have H := neg_abs_le (b*(x:ℝ)*(y:ℝ))
    rw [abs_mul,abs_mul,abs_of_nonneg hb] at H
    nlinarith only [H,mul_le_mul_of_nonneg_right ba (mul_nonneg (abs_nonneg (x:ℝ)) (abs_nonneg (y:ℝ)))]
  have dom : (y:ℝ)^2 ≤ 2*(n:ℝ) := by
    rw [E]
    nlinarith only [sq_nonneg (|(x:ℝ)|-|(y:ℝ)|),sq_abs (x:ℝ),sq_abs (y:ℝ),sq_nonneg (x:ℝ)]
  have np : 0 ≤ (n:ℝ) := by nlinarith only [dom,sq_nonneg (y:ℝ)]
  have bound : (L-2*ε)*(n:ℝ) ≤ M := by
    have H := mul_le_mul_of_nonneg_right near (sq_nonneg (y:ℝ))
    have J := mul_le_mul_of_nonneg_left dom ep.le
    have K := mul_le_mul_of_nonneg_right la np
    rw [E] at J K ⊢
    nlinarith only [xy,short,H,J,K]
  have n7 : n < 7 := by
    by_contra! h
    have H : (7:ℝ)≤n := by exact_mod_cast h
    linarith only [bound,margin,mul_le_mul_of_nonneg_left H pos.le]
  have sqx : 3*x^2 ≤ 4*n := by
    dsimp [n]
    nlinarith only [sq_nonneg (|x|-2*|y|),sq_abs x,sq_abs y]
  have sqy : 3*y^2 ≤ 4*n := by
    dsimp [n]
    nlinarith only [sq_nonneg (|y|-2*|x|),sq_abs x,sq_abs y]
  have small (z : ℤ) (H : 3*z^2 ≤ 4*n) : |z|≤2 := by
    by_contra! large
    have Z : 3 ≤ |z| := by omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr Z) (show 0≤|z|+3 by positivity),sq_abs z,
      H,show n≤6 by omega]
  have X := small x sqx
  have Y := small y sqy
  refine ⟨X,Y,?_⟩
  change |x+y|≤3
  by_contra! large
  rw [abs_le] at X Y
  rw [lt_abs] at large
  have cases : (x=2 ∧ y=2) ∨ (x= -2 ∧ y= -2) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at short <;> linarith

/-- Only the lower bound on nonzero integer vectors is assumed. The infimum need not
be supplied with a minimizing vector. The coordinates and their signs are common to all inputs. -/
theorem short_box {A B C L M : ℝ} (hL : 0<L) (hM : M<7*L)
    (minimum : ∀ u : V, u≠0 → L ≤ sqNorm A B C u) :
    ∃ U V' : V, ∀ p : V, sqNorm A B C p ≤ M →
      ∃ z : V, Box z ∧ p=z.1 • U+z.2 • V' := by
  let Q := sqNorm A B C
  let S : Set ℝ := {r | ∃ u : V, u≠0 ∧ Q u=r}
  have ne : S.Nonempty := ⟨_,(1,0),by decide,rfl⟩
  have low : L ∈ lowerBounds S := by rintro _ ⟨u,n,rfl⟩; exact minimum u n
  let l := sInf S
  have Ll : L ≤ l := le_csInf ne low
  have minl (u : V) (n : u≠0) : l ≤ Q u := csInf_le ⟨L,low⟩ ⟨u,n,rfl⟩
  let ε := min (L/4) ((7*L-M)/28)
  have ep : 0<ε := lt_min (by positivity) (by linarith)
  have eL : ε≤L/4 := min_le_left ..
  have eM : ε≤(7*L-M)/28 := min_le_right ..
  obtain ⟨_,⟨u,u0,rfl⟩,us⟩ := exists_lt_of_csInf_lt ne (show l<l+ε by linarith)
  obtain ⟨v,d⟩ := primitiveBasis (hL.trans_le Ll) minl u0 (show Q u<3*l by linarith)
  let a := Q u
  have ap : 0<a := hL.trans_le (minimum u u0)
  let t := pair A B C u v / a
  let m := -⌊t+1/2⌋
  let v' := m • u + v
  have dv : det u v'=1 := by
    change det u (m • u+v)=1
    rw [threeBounds% det_add_right,threeBounds% det_smul_right,threeBounds% det_self,d]; ring
  have v0 : v'≠0 := by intro z; rw [z] at dv; simp [det] at dv
  have val : pair A B C u v' = (t+(m:ℝ))*a := by
    have H : pair A B C u v' = (m:ℝ)*a+pair A B C u v := shift A B C u v m
    rw [H,add_mul,show t*a=pair A B C u v from div_mul_cancel₀ _ ap.ne']
    ring
  have I : -(1/2:ℝ) ≤ t+(m:ℝ) ∧ t+(m:ℝ) ≤ 1/2 := by
    have lo := Int.floor_le (t+1/2)
    have hi := Int.lt_floor_add_one (t+1/2)
    dsimp [m]; push_cast; constructor <;> linarith
  have P := mul_le_mul_of_nonneg_right I.1 ap.le
  have R := mul_le_mul_of_nonneg_right I.2 ap.le
  rw [←val] at P R
  let b := 2*pair A B C u v'
  have bb : -a≤b ∧ b≤a := by dsimp [b]; constructor <;> linarith
  let c := Q v'
  have near : a-ε≤c := by have H := minl v' v0; dsimp [a,c]; linarith
  have boxbound {b : ℝ} (hb : 0≤b) (ba : b≤a) := in_box (a:=a) (c:=c) (L:=L) (M:=M) (ε:=ε) (by linarith) ep
    (by linarith) (minimum u u0) (minimum v' v0) near hb ba
  have coords (p : V) : p = det p v' • u+det u p • v' := by
    simpa only [dv,one_smul] using det_smul_eq u v' p
  have value (p : V) : Q p = a*(det p v':ℝ)^2+b*(det p v':ℝ)*(det u p:ℝ)+c*(det u p:ℝ)^2 := by
    calc
      Q p = Q (det p v' • u+det u p • v') := congrArg Q (coords p)
      _ = _ := by rw [show Q = sqNorm A B C from rfl, expandQ]; dsimp [b,a,c,Q]; ring
  by_cases sign : 0≤b
  · refine ⟨u,v',fun p hp => ⟨(det p v',det u p),?_,coords p⟩⟩
    exact boxbound sign bb.2 _ _ ((value p).symm.le.trans hp)
  · refine ⟨u,-v',fun p hp => ⟨(det p v',-det u p),?_,?_⟩⟩
    · apply boxbound (b:= -b) (by linarith) (by linarith [bb.1])
      push_cast
      nlinarith only [value p,hp]
    · simpa using coords p

#print axioms short_box


abbrev Relation (u v w : V) (a b c : ℤ) := a • u + b • v + c • w = 0

def LocalRows (m : ℤ) (u v w : V) : Prop := ∀ a b c : ℤ, Relation u v w a b c →
  m ∣ a+b+c ∧ (a+b+c=0 → (19:ℤ) ∣ c-a)

private theorem det_box {u v : V} (U : Box u) (V' : Box v) : |det u v|≤6 := by
  obtain ⟨ux,uy,us⟩ := U
  obtain ⟨vx,vy,vs⟩ := V'
  have one {a b x y : ℤ} (h : |a|+|b|≤3) (X : |x|≤2) (Y : |y|≤2) :
      |a*y-b*x|≤6 := by
    calc
      _ ≤ |a*y|+|b*x| := abs_sub _ _
      _ ≤ 6 := by
        rw [abs_mul,abs_mul]
        linarith only [mul_le_mul_of_nonneg_left Y (abs_nonneg a),
          mul_le_mul_of_nonneg_left X (abs_nonneg b),h]
  have same {x y : ℤ} (h : 0 ≤ x*y) (S : |x+y|≤3) : |x|+|y|≤3 := by
    rcases mul_nonneg_iff.mp h with ⟨X,Y⟩|⟨X,Y⟩
    · simpa only [abs_of_nonneg X,abs_of_nonneg Y,abs_of_nonneg (add_nonneg X Y)] using S
    · simpa only [abs_of_nonpos X,abs_of_nonpos Y,abs_of_nonpos (add_nonpos X Y),neg_add] using S
  by_cases U' : 0≤u.1*u.2
  · exact one (same U' us) vx vy
  by_cases V'' : 0≤v.1*v.2
  · have eq : det u v = -(det v u) := by unfold det; ring
    rw [eq,abs_neg]
    exact one (same V'' vs) ux uy
  have prod : 0≤(u.1*v.2)*(u.2*v.1) := by
    rw [show (u.1*v.2)*(u.2*v.1)=(u.1*u.2)*(v.1*v.2) by ring]
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge U') (le_of_not_ge V'')
  have bound {x y : ℤ} (X : |x|≤2) (Y : |y|≤2) : |x*y|≤4 := by
    rw [abs_mul]; exact mul_le_mul X Y (abs_nonneg _) (by decide)
  have H := bound ux vy
  have J := bound uy vx
  unfold det
  rw [abs_le] at H J ⊢
  rcases mul_nonneg_iff.mp prod with h|h <;> omega

private theorem minors (u v w : V) :
    Relation u v w (det v w) (det w u) (det u v) := by
  have E := det_smul_eq u v w
  rw [show det w v = -det v w by unfold det; ring,
    show det u w = -det w u by unfold det; ring] at E
  unfold Relation
  rw [E]; module

private theorem row_value {u v w : V} {a b c : ℤ} (r : Relation u v w a b c) (f : V →+ ℤ) :
    a*f u+b*f v+c*f w=0 := by
  have H := congrArg f r
  rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zero] at H
  simpa only [Int.zsmul_eq_mul] using H

private theorem no_all {m a b c : ℤ} {u v w : V} (hm : m=10 ∨ m=38)
    (loc : LocalRows m u v w) (r : Relation u v w a b c) (S : |a+b+c|=10)
    (d : ℤ) (D : d=2 ∨ d=5) : ¬ (d∣a ∧ d∣b ∧ d∣c) := by
  rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩
  have scaled : d • (i • u+j • v+k • w)=0 := by
    simpa only [Relation,smul_add,mul_smul] using r
  have R := loc i j k ((smul_eq_zero_iff_right (by omega : d≠0)).mp scaled)
  rw [abs_eq (by decide : (0:ℤ)≤10)] at S
  have R' := R.1
  rcases hm with rfl|rfl <;> rcases D with rfl|rfl <;> omega

private theorem eliminate_five {a b c : ℤ} {u v w : V} (r : Relation u v w a b c)
    (S : |a+b+c|=10) (primitive : ¬((5:ℤ)∣a ∧ 5∣b ∧ 5∣c))
    (V' : Box v) (W : Box w) (neq : v≠w) : ¬ (5:ℤ)∣a := by
  intro A
  rw [abs_eq (by decide : (0:ℤ)≤10)] at S
  have BC : (5:ℤ)∣b+c := by omega
  have B : ¬(5:ℤ)∣b := by omega
  have coord (f : V →+ ℤ) : (5:ℤ)∣f v - f w := by
    obtain ⟨i,hi⟩ := A
    obtain ⟨j,hj⟩ := BC
    have d : (5:ℤ)∣ b*(f v-f w) := by
      refine ⟨-(i*f u+j*f w),?_⟩
      linear_combination row_value r f - f u*hi - f w*hj
    exact ((show Prime (5:ℤ) by decide).dvd_mul.mp d).resolve_left B
  have X := coord (AddMonoidHom.fst ℤ ℤ)
  have Y := coord (AddMonoidHom.snd ℤ ℤ)
  change (5:ℤ) ∣ v.1-w.1 at X
  change (5:ℤ) ∣ v.2-w.2 at Y
  obtain ⟨vx,vy,_⟩ := V'
  obtain ⟨wx,wy,_⟩ := W
  rw [abs_le] at vx vy wx wy
  exact neq (Prod.ext (by omega) (by omega))

private theorem eliminate_threes {a b c : ℤ} {u v w : V}
    (r : Relation u v w a b c) (S : |a+b+c|=10) (W : Box w) (nw : w≠0) :
    ¬ ((3:ℤ)∣a ∧ 3∣b) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  rw [abs_eq (by decide : (0:ℤ)≤10)] at S
  have C : ¬(3:ℤ)∣c := by omega
  have coord (f : V →+ ℤ) : (3:ℤ)∣f w := by
    have D : (3:ℤ)∣c*f w := by
      refine ⟨-(i*f u+j*f v),?_⟩
      linear_combination row_value r f - f u*hi - f v*hj
    exact ((show Prime (3:ℤ) by decide).dvd_mul.mp D).resolve_left C
  have X := coord (AddMonoidHom.fst ℤ ℤ)
  have Y := coord (AddMonoidHom.snd ℤ ℤ)
  change (3:ℤ)∣w.1 at X
  change (3:ℤ)∣w.2 at Y
  obtain ⟨wx,wy,_⟩ := W
  rw [abs_le] at wx wy
  exact nw (Prod.ext (by change w.1=0; omega) (by change w.2=0; omega))

private theorem affine_case {u v w : V} (U : Box u) (V' : Box v) (W : Box w) {m : ℤ}
    (loc : LocalRows m u v w) (H : det v w+det w u+det u v=0) :
    u+w=(2:ℤ) • v := by
  unfold det at H
  have first : Relation u v w (w.1-v.1) (u.1-w.1) (v.1-u.1) := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_zero,Prod.snd_zero,Int.zsmul_eq_mul] <;> nlinarith only [H]
  have second : Relation u v w (w.2-v.2) (u.2-w.2) (v.2-u.2) := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_zero,Prod.snd_zero,Int.zsmul_eq_mul] <;> nlinarith only [H]
  have X := (loc _ _ _ first).2 (by ring)
  have Y := (loc _ _ _ second).2 (by ring)
  obtain ⟨ux,uy,_⟩ := U
  obtain ⟨vx,vy,_⟩ := V'
  obtain ⟨wx,wy,_⟩ := W
  rw [abs_le] at ux uy vx vy wx wy
  exact Prod.ext (by change u.1+w.1=2*v.1; omega) (by change u.2+w.2=2*v.2; omega)

private theorem incompatible {a b c : ℤ} (ha : -6≤a ∧ a≤6) (hb : -6≤b ∧ b≤6)
    (hc : -6≤c ∧ c≤6) (S : a+b+c=10 ∨ a+b+c= -10)
    (n2 : ¬(2∣a ∧ 2∣b ∧ 2∣c)) (A : ¬5∣a) (B : ¬5∣b) (C : ¬5∣c)
    (AB : ¬(3∣a ∧ 3∣b)) (BC : ¬(3∣b ∧ 3∣c)) (CA : ¬(3∣c ∧ 3∣a)) : False := by
  have limits (n : ℤ) (h : -6≤n ∧ n≤6) (n5 : ¬5∣n) :
      (¬2∣n → -3≤n ∧ n≤3) ∧ (¬3∣n → -4≤n ∧ n≤4) ∧
      (¬2∣n → ¬3∣n → -1≤n ∧ n≤1) := by
    have H5 : n≠5 ∧ n≠ -5 := by constructor <;> rintro rfl <;> exact n5 (by decide)
    have H6 (h3 : ¬3∣n) : n≠6 ∧ n≠ -6 ∧ n≠3 ∧ n≠ -3 := by
      refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> exact h3 (by decide)
    constructor
    · omega
    constructor
    · intro h3; have := H6 h3; omega
    · intro h2 h3; have := H6 h3; omega
  have twoOdd {x y z : ℤ} (X : -6≤x ∧ x≤6) (Y : -6≤y ∧ y≤6) (Z : -6≤z ∧ z≤6)
      (x5 : ¬5∣x) (y5 : ¬5∣y) (z5 : ¬5∣z) (x2 : ¬2∣x) (y2 : ¬2∣y)
      (xy : ¬(3∣x ∧ 3∣y)) (yz : ¬(3∣y ∧ 3∣z)) (zx : ¬(3∣z ∧ 3∣x)) :
      -8≤x+y+z ∧ x+y+z≤8 := by
    have x3 := (limits x X x5).1 x2
    have y3 := (limits y Y y5).1 y2
    by_cases hz : 3∣z
    · have X1 := (limits x X x5).2.2 x2 (fun t => zx ⟨hz,t⟩)
      have Y1 := (limits y Y y5).2.2 y2 (fun t => yz ⟨t,hz⟩)
      omega
    · have Z4 := (limits z Z z5).2.1 hz
      by_cases hx : 3∣x
      · have Y1 := (limits y Y y5).2.2 y2 (fun t => xy ⟨hx,t⟩)
        omega
      · have X1 := (limits x X x5).2.2 x2 hx
        omega
  have evenS : (2:ℤ)∣a+b+c := by omega
  by_cases a2 : 2∣a
  · have b2 : ¬2∣b := by omega
    have c2 : ¬2∣c := by omega
    have := twoOdd hb hc ha B C A b2 c2 BC CA AB
    omega
  · by_cases b2 : 2∣b
    · have c2 : ¬2∣c := by omega
      have := twoOdd hc ha hb C A B c2 a2 CA AB BC
      omega
    · have := twoOdd ha hb hc A B C a2 b2 AB BC CA
      omega

private theorem box_progression {u v w : V} (U : Box u) (V' : Box v) (W : Box w)
    {m : ℤ} (hm : m=10 ∨ m=38) (loc : LocalRows m u v w) : u+w=(2:ℤ) • v := by
  let a := det v w
  let b := det w u
  let c := det u v
  have r : Relation u v w a b c := minors u v w
  have ha : |a|≤6 := det_box V' W
  have hb : |b|≤6 := det_box W U
  have hc : |c|≤6 := det_box U V'
  by_cases z : a+b+c=0
  · exact affine_case U V' W loc z
  have d := (loc _ _ _ r).1
  rw [abs_le] at ha hb hc
  have S : |a+b+c|=10 := by
    rw [abs_eq (by decide : (0:ℤ)≤10)]
    rcases hm with rfl|rfl <;> omega
  have n2 := no_all hm loc r S 2 (.inl rfl)
  have n5 := no_all hm loc r S 5 (.inr rfl)
  have rr : Relation v w u b c a := by simpa only [Relation,add_comm,add_assoc,add_left_comm] using r
  have rt : Relation w u v c a b := by simpa only [Relation,add_comm,add_assoc,add_left_comm] using r
  have T : |b+c+a|=10 := by rwa [show b+c+a=a+b+c by ring]
  have F : |c+a+b|=10 := by rwa [show c+a+b=a+b+c by ring]
  have reg (h : m∣1) : False := by rcases hm with rfl|rfl <;> norm_num at h
  have nu : u≠0 := by intro e; exact reg (by simpa using (loc 1 0 0 (by simp [Relation,e])).1)
  have nv : v≠0 := by intro e; exact reg (by simpa using (loc 0 1 0 (by simp [Relation,e])).1)
  have nw : w≠0 := by intro e; exact reg (by simpa using (loc 0 0 1 (by simp [Relation,e])).1)
  have uv : u≠v := by intro e; have h := (loc 1 (-1) 0 (by simp [Relation,e])).2 (by decide); norm_num at h
  have vw : v≠w := by intro e; have h := (loc 0 1 (-1) (by simp [Relation,e])).2 (by decide); norm_num at h
  have wu : w≠u := by intro e; have h := (loc (-1) 0 1 (by simp [Relation,e])).2 (by decide); norm_num at h
  have A := eliminate_five r S n5 V' W vw
  have B := eliminate_five rr T (by tauto) W U wu
  have C := eliminate_five rt F (by tauto) U V' uv
  have AB := eliminate_threes r S W nw
  have BC := eliminate_threes rr T U nu
  have CA := eliminate_threes rt F V' nv
  exfalso
  rw [abs_eq (by decide : (0:ℤ)≤10)] at S
  exact incompatible ha hb hc S n2 A B C AB BC CA

/-- All rank-two triples below the strict bound satisfying the transverse coefficient
conditions form a group progression. This also covers collinear and repeated vectors. -/
theorem progression_of_short {A B C L : ℝ} (pos : 0<L)
    (minimum : ∀ t : V, t≠0 → L≤ sqNorm A B C t) {u v w : V}
    (U : sqNorm A B C u<7*L) (V' : sqNorm A B C v<7*L) (W : sqNorm A B C w<7*L)
    {m : ℤ} (hm : m=10 ∨ m=38) (localRows : LocalRows m u v w) : u+w=(2:ℤ) • v := by
  let Q := sqNorm A B C
  let M := max (Q u) (max (Q v) (Q w))
  obtain ⟨e,f,choose⟩ := short_box (M:=M) pos (max_lt U (max_lt V' W)) minimum
  obtain ⟨i,I,ui⟩ := choose u (le_max_left ..)
  obtain ⟨j,J,vj⟩ := choose v ((le_max_left ..).trans (le_max_right ..))
  obtain ⟨k,K,wk⟩ := choose w ((le_max_right ..).trans (le_max_right ..))
  let lift : V →+ V := {
    toFun := fun z => z.1 • e+z.2 • f
    map_zero' := by simp
    map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_zsmul]; abel }
  have lift_eq (z : V) : lift z=z.1 • e+z.2 • f := rfl
  have li : lift i=u := (lift_eq i).trans ui.symm
  have lj : lift j=v := (lift_eq j).trans vj.symm
  have lk : lift k=w := (lift_eq k).trans wk.symm
  have rows : LocalRows m i j k := by
    intro a b c h
    apply localRows
    simpa only [map_add,map_zsmul,map_zero,li,lj,lk] using congrArg lift h
  simpa only [map_add,map_zsmul,li,lj,lk] using congrArg lift (box_progression I J K hm rows)

theorem no_short_rank_two {A B C L : ℝ} (pos : 0<L)
    (minimum : ∀ t : V, t≠0 → L≤ sqNorm A B C t) {u v w : V}
    (U : sqNorm A B C u<7*L) (V' : sqNorm A B C v<7*L) (W : sqNorm A B C w<7*L)
    {m : ℤ} (hm : m=10 ∨ m=38) (rows : LocalRows m u v w) (noAP : u+w≠(2:ℤ) • v) : False :=
  noAP (progression_of_short pos minimum U V' W hm rows)

#print axioms progression_of_short
#print axioms no_short_rank_two


private abbrev left : V := (-3,1)
private abbrev center : V := (1,0)
private abbrev right : V := (-1,3)

theorem hexagonal_minimum (z : V) (nz : z≠0) : 1≤ sqNorm 1 1 1 z := by
  rcases z with ⟨x,y⟩
  have E : 2*(x^2+x*y+y^2)=x^2+y^2+(x+y)^2 := by ring
  have N : x≠0 ∨ y≠0 := by
    by_contra! h
    exact nz (Prod.ext h.1 h.2)
  have pos : 0<x^2+x*y+y^2 := by
    rcases N with h|h
    · nlinarith only [E,sq_pos_of_ne_zero h,sq_nonneg y,sq_nonneg (x+y)]
    · nlinarith only [E,sq_pos_of_ne_zero h,sq_nonneg x,sq_nonneg (x+y)]
  change 1≤1*(x:ℝ)^2+1*x*y+1*y^2
  simp only [one_mul]
  exact_mod_cast (show 1≤x^2+x*y+y^2 by omega)

/-- On the boundary the physical coefficient tests are compatible with a nonprogression. -/
theorem equality_example :
    ∃ u v w : V, sqNorm 1 1 1 u=7 ∧ sqNorm 1 1 1 v=1 ∧ sqNorm 1 1 1 w=7 ∧
      LocalRows 10 u v w ∧ Relation u v w 3 8 (-1) ∧ u+w≠(2:ℤ) • v := by
  refine ⟨left,center,right,?_,?_,?_,?_,by decide,by decide⟩
  · norm_num [threeBounds% sqNorm_formula,left]
  · norm_num [threeBounds% sqNorm_formula,center]
  · norm_num [threeBounds% sqNorm_formula,right]
  · intro a b c r
    have X := congrArg Prod.fst r
    have Y := congrArg Prod.snd r
    change a*(-3)+b*1+c*(-1)=0 at X
    change a*1+b*0+c*3=0 at Y
    constructor <;> omega

#print axioms hexagonal_minimum
#print axioms equality_example
end MagicSquareAxisRankLattice.Seven
