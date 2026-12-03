import MagicSquareResearch.Circle34225OtherHalving
import MagicSquareResearch.Circle289TwistChart
import Mathlib.Data.ZMod.Units

/-! Primitive homogeneous coordinates for the three square classes of an upper point. -/
namespace Circle34225Other.Descent

private theorem cubic_den_square {a b : ℤ} {x y : ℚ}
    (h : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    ∃ s : ℕ, x.den = s ^ 2 := by
  let u := x.num
  let v : ℤ := x.den
  let f := u ^ 3 + v * (a * u ^ 2 + b * u * v)
  have hv : 0 < v := by dsimp [v]; exact_mod_cast x.den_pos
  have hvq : (v : ℚ) ≠ 0 := by positivity
  have cp : IsCoprime u v := Int.isCoprime_iff_nat_coprime.mpr (by simpa [u, v] using x.reduced)
  have cf : IsCoprime f (v ^ 3) := ((cp.pow_left (m := 3)).add_mul_left_left _).pow_right
  have heq : y ^ 2 = (f : ℚ) / ((v ^ 3 : ℤ) : ℚ) := by
    have hu : x = (u : ℚ) / (v : ℚ) := by simpa [u, v] using x.num_div_den.symm
    rw [h, hu]
    push_cast [f]
    field_simp
    ring
  have hh := congrArg (fun q : ℚ => (q.den : ℤ)) heq
  rw [Rat.den_pow, Rat.den_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_nat_coprime.mp cf)] at hh
  have hp : y.den ^ 2 = x.den ^ 3 := by dsimp [v] at hh; exact_mod_cast hh
  have hd : x.den ^ 2 ∣ y.den ^ 2 := ⟨x.den, by rw [hp, pow_succ]⟩
  obtain ⟨s, hs⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp hd
  refine ⟨s, ?_⟩
  have cancel : x.den ^ 2 * x.den = x.den ^ 2 * s ^ 2 := by
    rw [← pow_succ, ← mul_pow, ← hs, hp]
  exact mul_left_cancel₀ (pow_ne_zero _ x.den_ne_zero) cancel

private theorem int_of_squarefree_mul_square {d m : ℤ} {t : ℚ}
    (hd : Squarefree d) (eq : (d : ℚ) * t ^ 2 = (m : ℚ)) :
    ∃ n : ℤ, (n : ℚ) = t := by
  let D : ℤ := t.den
  have hD : 0 < D := by dsimp [D]; exact_mod_cast t.den_pos
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have frac : t = (t.num : ℚ) / (D : ℚ) := by simpa [D] using t.num_div_den.symm
  have cross := eq
  rw [frac] at cross
  field_simp at cross
  have intCross : d * t.num ^ 2 = m * D ^ 2 := by rw [mul_comm m]; exact_mod_cast cross
  have cp : IsCoprime t.num D := Int.isCoprime_iff_nat_coprime.mpr (by simpa [D] using t.reduced)
  have hdvd : D ^ 2 ∣ d := (cp.symm.pow_left.pow_right).dvd_of_dvd_mul_right ⟨m, by rw [intCross, mul_comm]⟩
  have unit : IsUnit D := hd D (by simpa only [pow_two] using hdvd)
  have one : t.den = 1 := by
    have hu := isUnit_iff_dvd_one.mp unit
    have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hu
    change (↑t.den : ℤ) ≤ 1 at bound
    have := t.den_pos
    omega
  exact ⟨t.num, (Rat.den_eq_one_iff _).mp one⟩

def IntegralRow (D : Bool) (k j l : ℕ) : Prop :=
  ∃ m n Q R S T : ℤ, IsCoprime m n ∧ n=Q^2 ∧ m=k*R^2 ∧
    m-(A D)*n=j*S^2 ∧ m-(B D)*n=l*T^2

private theorem coord {a b : ℤ} {x y : ℚ} (xp : 0<x)
    (h : y^2=x^3+a*x^2+b*x) :
    ∃ k : ℕ, Squarefree k ∧ k ∣ b.natAbs ∧ ∃ t : ℚ, x=k*t^2 := by
  obtain ⟨c,cs,cd,_,t,e⟩ := MagicSquareDescent195.quartic_of_point xp.ne' h
  have cp : 0 < (c:ℚ) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t))) (e ▸ xp)
  have hc : 0 ≤ c := le_of_lt (by exact_mod_cast cp)
  refine ⟨c.natAbs,Int.squarefree_natAbs.mpr cs,Int.natAbs_dvd_natAbs.mpr cd,t,?_⟩
  have eq := Int.natAbs_of_nonneg hc
  exact e.trans (by rw [←Int.cast_natCast,eq])

private theorem clear {k : ℕ} {m n Q e : ℤ} {x t : ℚ} (ks : Squarefree k)
    (hn : (n:ℚ)≠0) (hnQ : n=Q^2) (hx : x=(m:ℚ)/n) (ht : x-e=k*t^2) :
    ∃ R : ℤ, m-e*n=k*R^2 := by
  have eq : (k:ℚ)*((Q:ℚ)*t)^2=((m-e*n:ℤ):ℚ) := by
    push_cast
    rw [mul_pow,← Int.cast_pow,← hnQ]
    rw [hx] at ht
    field_simp [hn] at ht
    linear_combination -ht
  obtain ⟨R,H⟩ := int_of_squarefree_mul_square (d:=(k:ℤ)) (m:=m-e*n)
    (by simpa using ks) (t:=(Q:ℚ)*t) (by exact_mod_cast eq)
  have res : ((m-e*n:ℤ):ℚ)=(k:ℚ)*(R:ℚ)^2 := by rw [H]; exact eq.symm
  exact ⟨R,by exact_mod_cast res⟩

theorem upper_coordinates {D : Bool} {x y : ℚ} (up : Upper D x) (h : Curve D x y) :
    ∃ k j l : ℕ, Squarefree k ∧ Squarefree j ∧ Squarefree l ∧
      k ∣ (A D*B D).natAbs ∧ j ∣ (A D*(A D-B D)).natAbs ∧ l ∣ (B D*(B D-A D)).natAbs ∧
      IsSquare (k*j*l) ∧ IntegralRow D k j l ∧
      ∃ p q r : ℚ, x=k*p^2 ∧ x-(A D)=j*q^2 ∧ x-(B D)=l*r^2 := by
  unfold Curve at h
  have c0 : y^2=x^3+((-(A D+B D):ℤ):ℚ)*x^2+((A D*B D:ℤ):ℚ)*x := by push_cast; linear_combination h
  obtain ⟨k,ks,kd,p,hp⟩ := coord up.1 c0
  obtain ⟨j,js,jd,q,hq⟩ := coord (a:= 2*A D-B D) (b:= A D*(A D-B D)) up.2.1 (y:=y)
    (by push_cast; linear_combination h)
  obtain ⟨l,ls,ld,r,hr⟩ := coord (a:=2*B D-A D) (b:=B D*(B D-A D)) up.2.2 (y:=y)
    (by push_cast; linear_combination h)
  have pn : p≠0 := by intro H; exact up.1.ne' (by simp [hp,H])
  have qn : q≠0 := by intro H; exact up.2.1.ne' (by simp [hq,H])
  have rn : r≠0 := by intro H; exact up.2.2.ne' (by simp [hr,H])
  have sprod : IsSquare (k*j*l) := by
    apply Rat.isSquare_natCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨y/(p*q*r),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero pn qn) rn)),h,hq,hr,hp]
    push_cast; ring
  obtain ⟨Q,HQ⟩ := cubic_den_square c0
  let m := x.num
  let n : ℤ := x.den
  have n0 : (n:ℚ)≠0 := by dsimp [n]; exact_mod_cast x.den_ne_zero
  have nq : n=(Q:ℤ)^2 := by dsimp [n]; exact_mod_cast HQ
  have mx : x=(m:ℚ)/n := by simpa [m,n] using x.num_div_den.symm
  obtain ⟨R,RH⟩ := clear ks n0 nq mx (e:=0) (by simpa using hp)
  obtain ⟨S,SH⟩ := clear js n0 nq mx (e:=(A D)) (by simpa using hq)
  obtain ⟨T,TH⟩ := clear ls n0 nq mx (e:=(B D)) (by simpa using hr)
  exact ⟨k,j,l,ks,js,ls,kd,jd,ld,sprod,⟨m,n,Q,R,S,T,Int.isCoprime_iff_nat_coprime.mpr
    (by simpa [m,n] using x.reduced),nq,by simpa using RH,SH,TH⟩,p,q,r,hp,hq,hr⟩



structure Masks (N : ℕ) where
  plain : ℕ → ℕ
  first : ℕ → ℕ
  second : ℕ → ℕ
  infinity : List (ZMod N)

def possible {N : ℕ} (m : Masks N) (D : Bool) (k j l : ℕ) : Bool :=
  ((m.plain k &&& m.first j &&& m.second l) != 0) ||
  (decide (k.Coprime N) && m.infinity.any (fun n =>
    (m.plain j).testBit (((k:ZMod N)-(A D)*n).val) &&
    (m.plain l).testBit (((k:ZMod N)-(B D)*n).val)))

def Covers (N : ℕ) (s : ZMod N) (k mask : ℕ) : Prop :=
  ∀ t : ZMod N, mask.testBit (s+k*t^2).val = true

private theorem unit_int {p e : ℕ} (pp : p.Prime) (ep : 0<e) (z : ℤ) :
    IsUnit (z:ZMod (p^e)) ↔ ¬p ∣ z.natAbs := by
  have H := ZMod.isUnit_natCast_iff_not_dvd_pow (a:=z.natAbs) pp ep
  rw [← Int.cast_natCast,Int.natCast_natAbs] at H
  rcases le_or_gt 0 z with pos|neg
  · simpa only [abs_of_nonneg pos] using H
  · simpa only [abs_of_neg neg,Int.cast_neg,IsUnit.neg_iff] using H

theorem chart_sieve {p e : ℕ} (pp : p.Prime) (ep : 0<e) {D : Bool} {k j l : ℕ}
    (masks : Masks (p^e)) (row : IntegralRow D k j l)
    (ck : Covers (p^e) 0 k (masks.plain k)) (cj : Covers (p^e) 0 j (masks.plain j))
    (cl : Covers (p^e) 0 l (masks.plain l))
    (ca : Covers (p^e) ((A D)) j (masks.first j)) (cb : Covers (p^e) ((B D)) l (masks.second l))
    (ci : ∀ t : ZMod (p^e), ¬ t.val.Coprime (p^e) → t^2 ∈ masks.infinity) :
    possible masks D k j l = true := by
  obtain ⟨m,n,Q,R,S,T,cop,hn,hr,hs,ht⟩ := row
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let Z := ZMod (p^e)
  have he0 : (m:Z)=(k:Z)*(R:Z)^2 := by simpa [Z] using congrArg (fun z : ℤ => (z:Z)) hr
  have he1 : (m:Z)-(A D:Z)*(Q:Z)^2=(j:Z)*(S:Z)^2 := by
    rw [hn] at hs
    simpa [Z] using congrArg (fun z : ℤ => (z:Z)) hs
  have he2 : (m:Z)-(B D:Z)*(Q:Z)^2=(l:Z)*(T:Z)^2 := by
    rw [hn] at ht
    simpa [Z] using congrArg (fun z : ℤ => (z:Z)) ht
  have proj (v : Z) :
      (m:Z)*v^2=(k:Z)*((R:Z)*v)^2 ∧
      (m:Z)*v^2-(A D:Z)*((Q:Z)*v)^2=(j:Z)*((S:Z)*v)^2 ∧
      (m:Z)*v^2-(B D:Z)*((Q:Z)*v)^2=(l:Z)*((T:Z)*v)^2 := by
    exact ⟨by linear_combination v^2*he0,by linear_combination v^2*he1,by linear_combination v^2*he2⟩
  have inv (z : Z) (hz : IsUnit z) : ∃ t : Z, z*t=1 := by
    obtain ⟨u,rfl⟩ := hz
    exact ⟨↑u⁻¹,by simp⟩
  by_cases uq : IsUnit (Q:Z)
  · obtain ⟨v,hv⟩ := inv Q uq
    obtain ⟨a,b,c⟩ := proj v
    rw [hv,one_pow,mul_one] at b c
    have H0 := ck ((R:Z)*v)
    have H1 := ca ((S:Z)*v)
    have H2 := cb ((T:Z)*v)
    rw [zero_add,←a] at H0
    rw [←b,add_sub_cancel] at H1
    rw [←c,add_sub_cancel] at H2
    have nz : (masks.plain k &&& masks.first j &&& masks.second l) ≠ 0 := by
      intro ez
      have hh := congrArg (fun z : ℕ => z.testBit ((m:Z)*v^2).val) ez
      simp only [Nat.testBit_and,H0,H1,H2,Bool.and_self,Nat.zero_testBit] at hh
      contradiction
    simp [possible,nz]
  · have pq : p ∣ Q.natAbs := by simpa [unit_int pp ep] using uq
    have um : IsUnit (m:Z) := (unit_int pp ep m).mpr (by
      intro pm
      have pn : p ∣ n.natAbs := by rw [hn,Int.natAbs_pow,pow_two]; exact dvd_mul_of_dvd_left pq _
      exact pp.not_dvd_one ((Int.isCoprime_iff_nat_coprime.mp cop).gcd_eq_one ▸ Nat.dvd_gcd pm pn))
    rw [he0] at um
    obtain ⟨uk,ur⟩ := IsUnit.mul_iff.mp um
    obtain ⟨v,hv⟩ := inv R ((IsUnit.mul_iff.mp (by simpa only [pow_two] using ur)).1)
    obtain ⟨a,b,c⟩ := proj v
    rw [hv,one_pow,mul_one] at a
    rw [a] at b c
    have nb : ¬ IsUnit ((Q:Z)*v) := fun H => uq (IsUnit.mul_iff.mp H).1
    have bad : ¬ ((Q:Z)*v).val.Coprime (p^e) := by
      intro cp
      exact nb (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr cp)
    have bitj := cj ((S:Z)*v)
    have bitl := cl ((T:Z)*v)
    rw [zero_add,←b] at bitj
    rw [zero_add,←c] at bitl
    have hmem := ci ((Q:Z)*v) bad
    have cp := (ZMod.isUnit_iff_coprime _ _).mp uk
    apply Bool.or_eq_true_iff.mpr
    right
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    exact ⟨cp,_,hmem,bitj,bitl⟩


open MagicSquareCircle289Twist (products mem_products)

private def bits {N : ℕ} (a : ZMod N) (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | t::ts => 2^(a+k*(t:ZMod N)^2).val ||| bits a k ts

private theorem bit_mem {N : ℕ} (a : ZMod N) (k t : ℕ) {ts : List ℕ} (h : t∈ts) :
    (bits a k ts).testBit (a+k*(t:ZMod N)^2).val = true := by
  induction ts with
  | nil => simp at h
  | cons u us ih =>
    rw [bits,Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl|e
    · simp
    · simp [ih e]

private theorem covers_bits {N : ℕ} [NeZero N] (a : ZMod N) (k : ℕ) :
    Covers N a k (bits a k (List.range N)) := by
  intro t
  simpa only [ZMod.natCast_zmod_val] using
    bit_mem a k t.val (List.mem_range.mpr t.val_lt)

def autoMasks (N : ℕ) [NeZero N] (D : Bool) : Masks N where
  plain := fun k => bits (0:ZMod N) (k%N) (List.range N)
  first := fun k => bits ((A D):ZMod N) (k%N) (List.range N)
  second := fun k => bits ((B D):ZMod N) (k%N) (List.range N)
  infinity := ((List.range N).filter (fun t => !t.Coprime N)).map (fun (t : ℕ) => (t:ZMod N)^2)

private theorem covers_mod {N : ℕ} [NeZero N] (a : ZMod N) (k : ℕ) :
    Covers N a k (bits a (k%N) (List.range N)) := by
  intro t
  simpa only [ZMod.natCast_mod] using covers_bits a (k%N) t

theorem small_sieve {p e : ℕ} (hp : Nat.Prime p) (ep : 0<e) [NeZero (p^e)]
    {D : Bool} {k j l : ℕ} (row : IntegralRow D k j l) :
    possible (autoMasks (p^e) D) D k j l = true := by
  apply chart_sieve hp ep _ row (covers_mod 0 k) (covers_mod 0 j) (covers_mod 0 l)
    (covers_mod _ j) (covers_mod _ l)
  intro t ht
  apply List.mem_map.mpr
  refine ⟨t.val,List.mem_filter.mpr ⟨List.mem_range.mpr t.val_lt,by simp [ht]⟩,?_⟩
  rw [ZMod.natCast_zmod_val]


end Circle34225Other.Descent
