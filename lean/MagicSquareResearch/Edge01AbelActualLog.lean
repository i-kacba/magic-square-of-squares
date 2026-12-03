import MagicSquareResearch.Edge01AbelAnnularSeries
import MagicSquareResearch.Edge01AbelTraceLimit

/-! The finite rational logarithm has its actual annular coefficients on both charts. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial
open MagicSquareCenter.MixedAbelBoundary (logPartial)
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "K" => ℚ_[43]
local notation "O" => ℤ_[43]
local notation "F" => DiskField43
local instance : Algebra ℚ F := (diskFrac43.comp rationalScalar43).toAlgebra
variable {r : Radius} (rs : r.val<1)

theorem disk_integral (g : O⟦X⟧) (i : ℤ) :
    (disk rs (includeSeries43 g)).coeff i=up (g.map PadicInt.Coe.ringHom) i := by
  rw [disk_series,integral_coeff]

theorem disk_C (a : O) : disk rs (includeSeries43 (PowerSeries.C a))=scalar (a:K) := by
  rw [disk_series,integral_C]

theorem disk_X : disk rs (includeSeries43 (PowerSeries.X:O⟦X⟧))=mono 1 1 := by
  ext i
  rw [disk_series,integral_coeff,PowerSeries.map_X]
  by_cases s : 0 ≤ i
  · simp [up,s,PowerSeries.coeff_X,show (i.toNat=1 ↔ i=1) by omega]
  · simp [up,s,show i≠1 by omega]

theorem disk_scalar (a : K) : disk rs (diskScalar43 a)=scalar a := by
  obtain ⟨⟨b,c⟩,E⟩ := IsLocalization.surj (nonZeroDivisors O) a
  change a*(c.val:K)=(b:K) at E
  have H := congrArg ((disk rs).comp diskScalar43) E
  simp only [map_mul,RingHom.comp_apply,diskScalar43_integral,disk_C] at H
  have nz : (c.val:K)≠0 := by simpa only [ne_eq,PadicInt.coe_eq_zero] using mem_nonZeroDivisors_iff_ne_zero.mp c.property
  apply ((isUnit_iff_ne_zero.mpr nz).map (scalar (r:=r))).mul_left_inj.mp
  rw [H,←map_mul,E]

theorem D_disk_integral (g : O⟦X⟧) :
    D (disk rs (includeSeries43 g))=disk rs (includeSeries43 (PowerSeries.derivative O g)) := by
  ext i
  simp only [D_coeff,disk_series,integral_coeff]
  by_cases s : 0 ≤ i
  · lift i to ℕ using s
    simp [up,show 0 ≤ (i:ℤ)+1 by omega,PowerSeries.coeff_map,PowerSeries.coeff_derivative,mul_comm]
  · by_cases e : i+1=0
    · simp [e,up_neg _ (show i<0 by omega)]
    · simp [up_neg _ (show i+1<0 by omega),up_neg _ (show i<0 by omega)]

theorem D_disk (w : BoundedDisk43) : D (disk rs w)=disk rs (diskDerivative43 w) := by
  obtain ⟨e,g,hg⟩ := IsLocalization.Away.surj uniformizer43 w
  let c := includeSeries43 uniformizer43
  change w*c^e=includeSeries43 g at hg
  have dc : diskDerivative43 c=0 := by
    simp [c,uniformizer43,diskDerivative43_series]
  have C : D (disk rs c)=0 := by
    rw [D_disk_integral]; simp [uniformizer43]
  have J := congrArg D (congrArg (disk rs) hg)
  have H := congrArg (disk rs) (congrArg diskDerivative43 hg)
  simp only [map_mul,map_pow,D.leibniz,D.leibniz_pow,C,smul_zero,mul_zero,zero_add,
    D_disk_integral,smul_eq_mul] at J
  simp only [diskDerivative43.leibniz,diskDerivative43.leibniz_pow,dc,
    smul_zero,mul_zero,zero_add,diskDerivative43_series,smul_eq_mul,map_mul,map_pow] at H
  have U : IsUnit (disk rs c ^ e) :=
    ((IsLocalization.Away.algebraMap_isUnit (S:=BoundedDisk43) uniformizer43).map (disk rs)).pow e
  exact U.mul_right_inj.mp (J.trans H.symm)



theorem reverse_coeff (P : Polynomial O) (k : ℤ) :
    up ((P:O⟦X⟧).map PadicInt.Coe.ringHom) (k+P.natDegree)=down (P.reverse:O⟦X⟧) k := by
  let d := P.natDegree
  by_cases a : k + d < 0
  · rw [up_neg _ a]
    have b : P.reverse.natDegree<(-k).toNat := P.reverse_natDegree_le.trans_lt (by dsimp [d] at a; omega)
    simp [down,up,PowerSeries.coeff_map,Polynomial.coeff_eq_zero_of_natDegree_lt b]
  · by_cases s : k≤0
    · have h : (-k).toNat≤P.natDegree := by dsimp [d] at a; omega
      simp only [down,up,if_pos (show 0≤k+P.natDegree by omega),if_pos (show 0≤ -k by omega),
        PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_reverse,Polynomial.revAt_le h]
      rw [show (k+P.natDegree).toNat=P.natDegree-(-k).toNat by omega]
    · have b : P.natDegree<(k+P.natDegree).toNat := by omega
      simp [down,up,s,show 0≤k+P.natDegree by omega,PowerSeries.coeff_map,Polynomial.coeff_eq_zero_of_natDegree_lt b]

def inverseSeries (d : ℕ) (v : O⟦X⟧) {ρ : ℝ} (rp : 0≤ρ) (hr : ρ<r.val)
    (decay : ∀ n, ‖v.coeff n‖≤ρ^n) : Series r :=
  mono (-(d:ℤ)) 1 * negative v rp hr decay

theorem prepared_inverse_mul (rs : r.val<1) (P : Polynomial O) (v : O⟦X⟧)
    (inv : (P.reverse:O⟦X⟧)*v=1) {ρ : ℝ} (rp : 0≤ρ) (hr : ρ<r.val)
    (decay : ∀ n, ‖v.coeff n‖≤ρ^n) :
    disk rs (includeSeries43 (P:O⟦X⟧))*inverseSeries P.natDegree v rp hr decay=1 := by
  rw [inverseSeries,←mul_assoc,mul_comm (disk rs _) (mono _ _)]
  ext k
  rw [mul_coeff]
  have E : (mono (-(P.natDegree:ℤ)) (1:K)*disk rs (includeSeries43 (P:O⟦X⟧))).coeff=down (P.reverse:O⟦X⟧) := by
    funext j
    rw [mono_mul,one_mul,sub_neg_eq_add,disk_integral,reverse_coeff]
  rw [E]
  change convolution (fun i => up _ (-i)) (fun i => up _ (-i)) k=_
  rw [reflect_mul,←up_mul,←map_mul,inv,map_one]
  by_cases h : k=0
  · subst k; simp [up,PowerSeries.coeff_one]
  · by_cases p : 0≤ -k
    · have n : (-k).toNat≠0 := by omega
      simp [up,PowerSeries.coeff_one,n,h]
    · simp [up,h]; omega

theorem prepared_coeff (rs : r.val<1) (d : ℕ) (f v : O⟦X⟧) {ρ : ℝ}
    (rp : 0≤ρ) (hr : ρ<r.val) (decay : ∀ n, ‖v.coeff n‖≤ρ^n) (k : ℤ) :
    (disk rs (includeSeries43 f)*inverseSeries d v rp hr decay).coeff k =
    quotientCoeff d f v k := by
  rw [inverseSeries,mul_left_comm,mono_mul,one_mul,sub_neg_eq_add,mul_coeff]
  let s := k+(d:ℤ)
  let t (i : ℤ) := up (f.map PadicInt.Coe.ringHom) i * down v (s-i)
  let j (n : ℕ) : ℤ := n+(s.toNat:ℤ)
  have J : Function.Injective j := by intro m n e; dsimp [j] at e; omega
  have sup : Function.support t ⊆ Set.range j := by
    intro i hi
    have H : 0 ≤ i ∧ s ≤ i := by
      by_contra! h
      by_cases a : 0 ≤ i
      · exact hi (by change up _ i * up _ (-(s-i))=0; rw [up_neg _ (show -(s-i)<0 by have := h a; omega),mul_zero])
      · exact hi (by simp [t,up_neg _ (show i<0 by omega)])
    exact ⟨(i-s.toNat).toNat,by dsimp [j]; omega⟩
  have S : (disk rs (includeSeries43 f)).coeff=up (f.map PadicInt.Coe.ringHom) := funext (disk_integral rs f)
  rw [S]
  change (∑' i,t i)=_
  rw [←J.tsum_eq sup]
  unfold quotientCoeff
  apply tsum_congr; intro n
  have pos : 0≤j n := by dsimp [j]; omega
  have neg : 0≤ -(s-j n) := by dsimp [j]; omega
  simp only [t,down,up,if_pos pos,if_pos neg,PowerSeries.coeff_map,
    show (j n).toNat=n+s.toNat by dsimp [j]; omega,
    show (-(s-j n)).toNat=n+(-s).toNat by dsimp [j]; omega]
  rfl



variable {rs}

def Rep (rs : r.val<1) (f : F) (x : Series r) : Prop :=
  ∃ a b : BoundedDisk43, b≠0 ∧ IsUnit (disk rs b) ∧ f*diskFrac43 b=diskFrac43 a ∧ x*disk rs b=disk rs a

theorem Rep.regular (w : BoundedDisk43) : Rep rs (diskFrac43 w) (disk rs w) :=
  ⟨w,1,one_ne_zero,by simp,by simp [diskFrac43],by simp⟩

theorem Rep.unique {f : F} {x y : Series r} (hx : Rep rs f x) (hy : Rep rs f y) : x=y := by
  obtain ⟨a,b,_,ub,Fx,X⟩ := hx
  obtain ⟨c,d,_,ud,Fy,Y⟩ := hy
  have E : a*d=c*b := by
    apply IsFractionRing.injective BoundedDisk43 F
    simp only [map_mul]
    change diskFrac43 a*diskFrac43 d=diskFrac43 c*diskFrac43 b
    rw [←Fx,←Fy]; ring
  have H := congrArg (disk rs) E
  simp only [map_mul] at H
  apply (ub.mul ud).mul_left_inj.mp
  linear_combination disk rs d*X - disk rs b*Y + H

theorem Rep.mul {f g : F} {x y : Series r} (hx : Rep rs f x) (hy : Rep rs g y) : Rep rs (f*g) (x*y) := by
  obtain ⟨a,b,bn,ub,Fx,X⟩ := hx
  obtain ⟨c,d,dn,ud,Fy,Y⟩ := hy
  refine ⟨a*c,b*d,mul_ne_zero bn dn,by rw [map_mul]; exact ub.mul ud,?_,?_⟩
  · simp only [diskFrac43,map_mul] at Fx Fy ⊢
    rw [←Fx,←Fy]; ring
  · simp only [map_mul]; rw [←X,←Y]; ring

theorem Rep.add {f g : F} {x y : Series r} (hx : Rep rs f x) (hy : Rep rs g y) : Rep rs (f+g) (x+y) := by
  obtain ⟨a,b,bn,ub,Fx,X⟩ := hx
  obtain ⟨c,d,dn,ud,Fy,Y⟩ := hy
  refine ⟨a*d+c*b,b*d,mul_ne_zero bn dn,by rw [map_mul]; exact ub.mul ud,?_,?_⟩
  · simp only [diskFrac43,map_mul,map_add] at Fx Fy ⊢
    rw [←Fx,←Fy]; ring
  · simp only [map_mul,map_add]; rw [←X,←Y]; ring

theorem Rep.neg {f : F} {x : Series r} (hx : Rep rs f x) : Rep rs (-f) (-x) := by
  obtain ⟨a,b,bn,ub,H,E⟩ := hx
  exact ⟨-a,b,bn,ub,by simpa only [diskFrac43,map_neg,neg_mul] using congrArg Neg.neg H,
    by simpa only [map_neg,neg_mul] using congrArg Neg.neg E⟩

theorem Rep.sub {f g : F} {x y : Series r} (hx : Rep rs f x) (hy : Rep rs g y) : Rep rs (f-g) (x-y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Rep.one : Rep rs 1 1 := by simpa [diskFrac43] using (Rep.regular (rs:=rs) 1)
theorem Rep.pow {f : F} {x : Series r} (hx : Rep rs f x) (n : ℕ) : Rep rs (f^n) (x^n) := by
  induction n with
  | zero => simpa using (Rep.one (rs:=rs))
  | succ n ih => simpa only [pow_succ] using ih.mul hx

theorem Rep.derivative {f : F} {x : Series r} (H : Rep rs f x) : Rep rs (fieldDerivative43 f) (D x) := by
  obtain ⟨a,b,bn,ub,E,J⟩ := H
  refine ⟨diskDerivative43 a*b-a*diskDerivative43 b,b^2,pow_ne_zero _ bn,by rw [map_pow]; exact ub.pow _,?_,?_⟩
  · have L := congrArg fieldDerivative43 E
    simp only [fieldDerivative43.leibniz,fieldDerivative43_disk,smul_eq_mul] at L
    simp only [diskFrac43,map_pow,map_mul,map_sub] at L E ⊢
    linear_combination (algebraMap BoundedDisk43 F b)*L - (algebraMap BoundedDisk43 F (diskDerivative43 b))*E
  · have L := congrArg D J
    simp only [D.leibniz,D_disk,smul_eq_mul] at L
    simp only [map_pow,map_sub,map_mul]
    linear_combination disk rs b*L - disk rs (diskDerivative43 b)*J

theorem Rep.aeval {f : F} {x : Series r} (H : Rep rs f x) (p : ℚ[X]) :
    Rep rs (aeval f p) (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial n a =>
    simp only [aeval_monomial]
    apply Rep.mul _ (H.pow n)
    change Rep rs (diskFrac43 (diskScalar43 (a:K))) (scalar (a:K))
    rw [←disk_scalar rs]; exact Rep.regular _

theorem Rep.finiteLog {f : F} {x : Series r} (H : Rep rs f x) (j : ℕ) :
    Rep rs (Polynomial.aeval f (logPartial j)) (finiteLog x j) := H.aeval _



/-- Coefficients of 1/(z-q) in the exterior coordinate 1/z. -/
def simplePole (q : K) : LaurentCoefficients
  | .ofNat _ => 0
  | .negSucc n => q^n

theorem simplePole_inverse (q : K) (i : ℤ) :
    simplePole q (i-1)-q*simplePole q i=if i=0 then 1 else 0 := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => change q^0-q*0=1; simp
    | succ n =>
      change simplePole q ((n+1:ℕ)-1:ℤ)-q*0=(if ((n+1:ℕ):ℤ)=0 then 1 else 0)
      rw [Nat.cast_add_one,add_sub_cancel_right,if_neg (by omega)]
      simp [simplePole]
  | negSucc n =>
    change q^(n+1)-q*q^n=0
    rw [pow_succ',sub_self]



def pole (q : K) (small : ‖q‖<r.val) : Series r where
  coeff := simplePole q
  good := by
    let j (n : ℕ) : ℤ := -((n:ℤ)+1)
    have J : Function.Injective j := by intro n m h; dsimp [j] at h; omega
    apply (J.summable_iff _).mp
    · have S := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg q) r.property.le)
        ((div_lt_one r.property).mpr small)).mul_right r.val⁻¹
      apply S.congr; intro n
      change (‖q‖/r.val)^n*r.val⁻¹=‖q^n‖*r.val^(-((n:ℤ)+1))
      rw [norm_pow,div_pow,zpow_neg,zpow_add_one₀ r.property.ne',zpow_natCast]
      field_simp [r.property.ne']
    · intro k hk
      have h : 0 ≤ k := by by_contra! h; exact hk ⟨(-k-1).toNat,by dsimp [j]; omega⟩
      lift k to ℕ using h
      simp [mass,simplePole]

theorem pole_mul (q : O) (small : ‖(q:K)‖<r.val) :
    disk rs (diskFactor43 q)*pole (q:K) small=1 := by
  rw [diskFactor43,map_sub,map_sub,disk_X,disk_C,sub_mul]
  ext k
  change (mono 1 1*pole (q:K) small - mono 0 (q:K)*pole (q:K) small).coeff k=_
  rw [sub_coeff,mono_mul,mono_mul,one_mul,sub_zero]
  exact simplePole_inverse _ _

theorem pole_rep (q : O) (small : ‖(q:K)‖<r.val) :
    Rep rs ((diskFrac43 (diskFactor43 q))⁻¹) (pole (q:K) small) := by
  have P := pole_mul (rs:=rs) q small
  have nz : diskFrac43 (diskFactor43 q)≠0 := (map_ne_zero_iff _ (IsFractionRing.injective BoundedDisk43 F)).mpr
    (diskFactor43_ne_zero q)
  exact ⟨1,diskFactor43 q,diskFactor43_ne_zero q,IsUnit.of_mul_eq_one _ P,
    by simp [diskFrac43,nz] at *,by rw [mul_comm,P,map_one]⟩

theorem log_relation {f : F} {h b : Series r} (H : Rep rs (f-1) h)
    (B : Rep rs (fieldDerivative43 f/f) b) : D h=(1+h)*b := by
  have U : Rep rs f (1+h) := by
    convert (Rep.one (rs:=rs)).add H using 1; ring
  have E : f*(fieldDerivative43 f/f)=fieldDerivative43 f := by
    by_cases z : f=0
    · simp [z]
    · field_simp
  have J := U.mul B
  rw [E] at J
  apply Rep.unique _ J
  simpa only [map_sub,fieldDerivative43.map_one_eq_zero,sub_zero] using H.derivative



theorem increment {g : F} {lower : ℝ} (P : AnnularFraction g lower) :
    ∃ h : Series ⟨P.radius,P.radius_pos⟩,
      Rep P.radius_lt_one (g-1) h ∧
        h.coeff=quotientCoeff P.denom.natDegree P.numerator P.reverseInverse := by
  obtain ⟨ρ,rp,hr,decay⟩ := P.inverse_decay
  let r : Radius := ⟨P.radius,P.radius_pos⟩
  let inv : Series r := inverseSeries P.denom.natDegree P.reverseInverse rp hr decay
  have E : disk P.radius_lt_one (includeSeries43 (P.denom:O⟦X⟧))*inv=1 :=
    prepared_inverse_mul P.radius_lt_one P.denom P.reverseInverse P.reverse_inverse rp hr decay
  have nz : includeSeries43 (P.denom:O⟦X⟧)≠0 :=
    (map_ne_zero_iff _ includeSeries43_injective).mpr
      (mt Polynomial.coe_eq_zero_iff.mp P.distinguished.monic.ne_zero)
  refine ⟨disk P.radius_lt_one (includeSeries43 P.numerator)*inv,
    ⟨includeSeries43 P.numerator,includeSeries43 (P.denom:O⟦X⟧),nz,
      IsUnit.of_mul_eq_one _ E,P.function_eq,?_⟩,?_⟩
  · rw [mul_assoc,mul_comm inv,E,mul_one]
  · exact funext (prepared_coeff P.radius_lt_one P.denom.natDegree P.numerator P.reverseInverse rp hr decay)

private theorem scalar_mul_coeff (a : K) (x : Series r) (i : ℤ) :
    (scalar a*x).coeff i=a*x.coeff i := by
  exact mono_mul 0 a x i |>.trans (by rw [sub_zero])

private theorem pole_letter (a : ℤ × O) (small : ‖(a.2:K)‖<r.val) :
    Rep rs ((a.1:F)/diskFrac43 (diskFactor43 a.2)) (scalar (a.1:K)*pole (a.2:K) small) := by
  have M := Rep.regular (rs:=rs) (a.1:BoundedDisk43)
  have S : disk rs (a.1:BoundedDisk43)=scalar (a.1:K) := by simp
  rw [S,map_intCast] at M
  simpa only [div_eq_mul_inv] using M.mul (pole_rep (rs:=rs) a.2 small)

private theorem poles (s : List (ℤ × O)) (small : ∀ a∈s, ‖(a.2:K)‖<r.val) :
    ∃ b : Series r, Rep rs (poleFunction s) b ∧
      ∀ i, b.coeff i=(if 0 ≤ i then 0 else signedMoment (fieldPoles s) ((-i-1).toNat)) := by
  induction s with
  | nil =>
    refine ⟨0,?_,?_⟩
    · simpa [poleFunction] using Rep.regular (rs:=rs) (0:BoundedDisk43)
    · intro i; simp [fieldPoles,signedMoment]
  | cons a t ih =>
    obtain ⟨b,hb,hc⟩ := ih (fun q hq => small q (List.mem_cons_of_mem _ hq))
    have sm := small a (List.mem_cons_self ..)
    refine ⟨scalar (a.1:K)*pole (a.2:K) sm+b,?_,?_⟩
    · exact (pole_letter a sm).add hb
    · intro i
      rw [add_coeff,scalar_mul_coeff,hc]
      cases i with
      | ofNat n => simp [pole,simplePole]
      | negSucc n => simp [pole,simplePole,fieldPoles,signedMoment]

theorem polar {g : F} {s : List (ℤ × O)} (P : LogInputs g s) :
    ∃ b : Series ⟨P.annulus.radius,P.annulus.radius_pos⟩,
      Rep P.annulus.radius_lt_one (logDerivative43 g) b ∧ b.coeff=P.derivativeCoeffs := by
  let r : Radius := ⟨P.annulus.radius,P.annulus.radius_pos⟩
  have sm : ∀ a∈s, ‖(a.2:K)‖<r.val := fun a ha =>
    (P.poles_inside a ha).trans_lt P.annulus.surrounds
  obtain ⟨b,B,H⟩ := poles (rs:=P.annulus.radius_lt_one) s sm
  let W : Series r := disk P.annulus.radius_lt_one (includeSeries43 P.regularSeries)
  have C := Rep.regular (r:=r) (rs:=P.annulus.radius_lt_one) (diskScalar43 P.regularScalar)
  rw [disk_scalar] at C
  refine ⟨scalar P.regularScalar*W+b,?_,?_⟩
  · rw [P.derivative_eq]
    exact (C.mul (Rep.regular (rs:=P.annulus.radius_lt_one) _)).add B
  · funext i
    rw [add_coeff,scalar_mul_coeff,H,LogInputs.derivativeCoeffs,polarCoefficients]
    dsimp only [W]
    rw [disk_series,integral_coeff]
    by_cases h : 0 ≤ i
    · simp only [up,h,if_true,PowerSeries.coeff_map,add_zero]
      rfl
    · simp [up,h]

/-- At each truncation the coefficient recurrence holds for the actual rational
logarithm, with its distinguished denominator and signed polar expansion. -/
theorem actual_finite_log {g : F} {s : List (ℤ × O)} (P : LogInputs g s) :
    ∃ L : ℕ → Series ⟨P.annulus.radius,P.annulus.radius_pos⟩,
      (∀ j, Rep P.annulus.radius_lt_one (aeval (g-1) (logPartial j)) (L j)) ∧
      P.finiteDerivative (fun j n => (L j).coeff (-((n:ℤ)+1))) := by
  obtain ⟨a,A,Ac⟩ := increment P.annulus
  obtain ⟨b,B,Bc⟩ := polar P
  refine ⟨finiteLog a,A.finiteLog,?_⟩
  intro j n
  have E := finiteLog_negative a b (log_relation A B) j n
  have ha : (-a).coeff=P.negIncrement := by
    funext i
    rw [neg_coeff,congrFun Ac i]
    rfl
  rw [ha,Bc] at E
  exact E

#print axioms actual_finite_log


end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

