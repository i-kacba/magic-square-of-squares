import MagicSquareResearch.CommonEdgeClass

/-! A common quadratic twist of the four edge cells splits when all four
corners and the center are rational squares. -/

namespace MagicSquareEdgeDescent

def CanScale (t : Fin 4 → ℚ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = n*t i

private theorem scale_exists (t : Fin 4 → ℚ) : ∃ n, CanScale t n := by
  let n := ∏ i : Fin 4, (t i).den
  refine ⟨n,Finset.prod_pos (fun i _ => (t i).den_pos),?_⟩
  intro i
  obtain ⟨k,hk⟩ : (t i).den ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨(t i).num*k,?_⟩
  rw [hk]
  push_cast
  have eq := (t i).num_div_den
  have e := (div_eq_iff (show ((t i).den : ℚ) ≠ 0 by exact_mod_cast (t i).den_ne_zero)).mp eq
  linear_combination (k:ℚ)*e

theorem least_scale (t : Fin 4 → ℚ) :
    ∃ (n : ℕ) (z : Fin 4 → ℤ), 0 < n ∧ (∀ i, (z i : ℚ)=n*t i) ∧
    ∀ p : ℕ, p.Prime → p ∣ n → ¬∀ i, (p:ℤ) ∣ z i := by
  classical
  have ex := scale_exists t
  let n := Nat.find ex
  obtain ⟨hn,hz⟩ := Nat.find_spec ex
  choose z eq using hz
  refine ⟨n,z,hn,eq,?_⟩
  intro p hp hpn hall
  obtain ⟨m,hm⟩ := hpn
  choose y hy using hall
  change 0 < n at hn
  have mp : 0 < m := by
    by_contra! h
    have hz : m=0 := by omega
    rw [hz,mul_zero] at hm
    omega
  have minimal := Nat.find_min' ex (m:=m) (show CanScale t m from ⟨mp,fun i => ⟨y i,by
    have e := eq i
    change (z i : ℚ)=(n:ℚ)*t i at e
    rw [hm,hy i] at e
    push_cast at e
    apply mul_left_cancel₀ (show (p:ℚ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination e⟩⟩)
  change n ≤ m at minimal
  have bigger : m < p*m := lt_mul_of_one_lt_left mp hp.one_lt
  omega

theorem squarefree_rep {a : ℚ} (ha : 0 < a) :
    ∃ (d : ℕ) (q : ℚ), Squarefree d ∧ a=(d:ℚ)*q^2 := by
  obtain ⟨d,r,e,hd⟩ := Nat.sq_mul_squarefree (a.num.natAbs*a.den)
  have hn : 0 ≤ a.num := Rat.num_nonneg.mpr ha.le
  have ea : (a.num : ℚ) = a*a.den := (div_eq_iff (show (a.den : ℚ) ≠ 0 by exact_mod_cast a.den_ne_zero)).mp a.num_div_den
  have en : ((a.num.natAbs : ℕ) : ℚ)=(a.num:ℚ) := by
    have hi : ((a.num.natAbs : ℕ) : ℤ)=a.num := Int.natAbs_of_nonneg hn
    simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t:ℚ)) hi
  have er : (r:ℚ)^2*d=(a.num:ℚ)*a.den := by exact en ▸ (show (r:ℚ)^2*d=(a.num.natAbs:ℚ)*a.den by exact_mod_cast e)
  rw [ea] at er
  refine ⟨d,(r:ℚ)/a.den,hd,?_⟩
  field_simp
  linear_combination -er

theorem class_dvd {d : ℕ} (hd : Squarefree d) {x : ℤ} {s : ℚ}
    (eq : (x:ℚ)=(d:ℚ)*s^2) : (d:ℤ) ∣ x := by
  have square : IsSquare ((d:ℤ)*x) := by
    apply Rat.isSquare_intCast_iff.mp
    push_cast
    exact ⟨(d:ℚ)*s,by rw [eq]; ring⟩
  obtain ⟨w,ew⟩ := square
  have hdz : Squarefree (d:ℤ) := Int.squarefree_natCast.mpr hd
  have dw : (d:ℤ) ∣ w := hdz.isRadical 2 w ⟨x, by simpa [pow_two] using ew.symm⟩
  obtain ⟨b,hb⟩ := dw
  refine ⟨b^2,?_⟩
  apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 from hdz.ne_zero)
  rw [hb] at ew
  linear_combination ew

private theorem parity_pair {a b n : ℤ} (e : a^2+b^2=2*n^2) : a%2=n%2 := by
  have h : (a:ZMod 4)^2+(b:ZMod 4)^2=2*(n:ZMod 4)^2 := by simpa using congrArg (fun z : ℤ => (z:ZMod 4)) e
  have table : ∀ a b n : ZMod 4, a^2+b^2=2*n^2 → a.val%2=n.val%2 := by decide
  have out := table _ _ _ h
  have val (t : ℤ) : (((t:ZMod 4).val%2 : ℕ) : ℤ)=t%2 := by
    rw [Int.natCast_mod, ZMod.val_intCast]
    omega
  simpa only [val] using congrArg (fun x : ℕ => (x:ℤ)) out

/-- The four edge cells of a grid whose five known roots have been
scaled primitively have no common prime divisor. -/
private theorem no_common_prime {n : ℕ} {a b c d : ℤ}
    (ac : a^2+b^2=2*(n:ℤ)^2) (bd : c^2+d^2=2*(n:ℤ)^2)
    (primitive : ∀ p : ℕ, p.Prime → p ∣ n →
      ¬((p:ℤ)∣a ∧ (p:ℤ)∣b ∧ (p:ℤ)∣c ∧ (p:ℤ)∣d))
    {p : ℕ} (hp : p.Prime) (eac : (p:ℤ)∣a^2+c^2-(n:ℤ)^2)
    (ead : (p:ℤ)∣a^2+d^2-(n:ℤ)^2) (ebc : (p:ℤ)∣b^2+c^2-(n:ℤ)^2)
    (ebd : (p:ℤ)∣b^2+d^2-(n:ℤ)^2) : False := by
  by_cases h2 : p=2
  · subst p
    have pa := parity_pair ac
    have pb := parity_pair (n:=(n:ℤ)) (a:=b) (b:=a) (by linarith only [ac])
    have pc := parity_pair bd
    have pd := parity_pair (n:=(n:ℤ)) (a:=d) (b:=c) (by linarith only [bd])
    have em : (2:ℤ)∣(n:ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero] at eac ⊢
      have sqpar (x : ℤ) : x^2%2=x%2 := by
        rw [pow_two,Int.mul_emod]
        rcases (show x%2=0 ∨ x%2=1 by omega) with hh|hh <;> rw [hh] <;> decide
      change (a^2+c^2-(n:ℤ)^2)%2=0 at eac
      rw [Int.sub_emod,Int.add_emod,sqpar,sqpar,sqpar,pa,pc] at eac
      omega
    exact primitive 2 hp (by exact_mod_cast em) (by
      simp only [Int.dvd_iff_emod_eq_zero] at em ⊢
      omega)
  · have pi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have p2 : ¬(p:ℤ) ∣ 2 := by
      intro hh
      have hh' : p ∣ 2 := by exact_mod_cast hh
      exact h2 ((Nat.dvd_prime Nat.prime_two).mp hh' |>.resolve_left hp.ne_one)
    have root {x s t : ℤ} (hs : (p:ℤ) ∣ s) (ht : (p:ℤ) ∣ t) (e : s+t=2*x^2) :
        (p:ℤ) ∣ x := by
      have hh := dvd_add hs ht
      rw [e] at hh
      exact pi.dvd_of_dvd_pow (pi.dvd_mul.mp hh |>.resolve_left p2)
    have en := root eac ebd (x:=(n:ℤ)) (by linarith only [ac,bd])
    exact primitive p hp (by exact_mod_cast en)
      ⟨root eac ead (by linarith only [bd]),root ebc ebd (by linarith only [bd]),
       root eac ebc (by linarith only [ac]),root ead ebd (by linarith only [ac])⟩

/-- With square center 1 and four square corner averages, a common
positive square class of the four edges is trivial. -/
theorem common_class_splits {A B C D : ℚ} (ha : 0 < A) (ad : A+D=2) (bc : B+C=2)
    (ab : IsSquare ((A+B)/2)) (cd : IsSquare ((C+D)/2))
    (ac : IsSquare ((A+C)/2)) (bd : IsSquare ((B+D)/2))
    (hb : IsSquare (B/A)) (hc : IsSquare (C/A)) (hd : IsSquare (D/A)) :
    IsSquare A ∧ IsSquare B ∧ IsSquare C ∧ IsSquare D := by
  obtain ⟨a,ea⟩ := ab.exists_sq
  obtain ⟨b,eb⟩ := cd.exists_sq
  obtain ⟨c,ec⟩ := ac.exists_sq
  obtain ⟨d,ed⟩ := bd.exists_sq
  obtain ⟨n,z,hn,hz,prim⟩ := least_scale ![a,b,c,d]
  have z0 : (z 0:ℚ) = n*a := by simpa using hz 0
  have z1 : (z 1:ℚ) = n*b := by simpa using hz 1
  have z2 : (z 2:ℚ) = n*c := by simpa using hz 2
  have z3 : (z 3:ℚ) = n*d := by simpa using hz 3
  have h01 : (z 0)^2+(z 1)^2=2*(n:ℤ)^2 := by
    have e : (z 0:ℚ)^2+(z 1:ℚ)^2=2*(n:ℚ)^2 := by
      rw [z0,z1,mul_pow,mul_pow,← ea,← eb]
      linear_combination (n:ℚ)^2*(ad+bc)/2
    exact_mod_cast e
  have h23 : (z 2)^2+(z 3)^2=2*(n:ℤ)^2 := by
    have e : (z 2:ℚ)^2+(z 3:ℚ)^2=2*(n:ℚ)^2 := by
      rw [z2,z3,mul_pow,mul_pow,← ec,← ed]
      linear_combination (n:ℚ)^2*(ad+bc)/2
    exact_mod_cast e
  obtain ⟨t,q,st,eqA⟩ := squarefree_rep ha
  have integral (i j : Fin 4) (f g W s : ℚ) (hi : (z i:ℚ)=n*f) (hj : (z j:ℚ)=n*g)
      (add : f^2+g^2-1=W) (et : W=t*s^2) :
      (t:ℤ) ∣ (z i)^2+(z j)^2-(n:ℤ)^2 := by
    apply class_dvd st (s:=(n:ℚ)*s)
    push_cast
    rw [hi,hj]
    linear_combination (n:ℚ)^2*(add+et)
  obtain ⟨xb,exb⟩ := hb.exists_sq
  obtain ⟨xc,exc⟩ := hc.exists_sq
  obtain ⟨xd,exd⟩ := hd.exists_sq
  have twist {w x : ℚ} (ex : w/A=x^2) : w=t*(q*x)^2 := by
    rw [(div_eq_iff ha.ne').mp ex,eqA]; ring
  have d0 := integral 0 2 a c A q z0 z2 (by linarith only [ea,ec,bc]) eqA
  have d1 := integral 0 3 a d B (q*xb) z0 z3 (by linarith only [ea,ed,ad]) (twist exb)
  have d2 := integral 1 2 b c C (q*xc) z1 z2 (by linarith only [eb,ec,ad]) (twist exc)
  have d3 := integral 1 3 b d D (q*xd) z1 z3 (by linarith only [eb,ed,bc]) (twist exd)
  have one : t=1 := by
    by_contra ht
    obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd ht
    have pt : (p:ℤ) ∣ (t:ℤ) := by exact_mod_cast hpt
    apply no_common_prime h01 h23 (p:=p) _ hp (pt.trans d0) (pt.trans d1) (pt.trans d2) (pt.trans d3)
    rintro p hp pn ⟨h0,h1,h2,h3⟩
    exact prim p hp pn (fun i => by fin_cases i <;> assumption)
  have sa : IsSquare A := ⟨q,by simpa [one,pow_two] using eqA⟩
  have lift {w : ℚ} (e : IsSquare (w/A)) : IsSquare w := by
    simpa [ha.ne'] using e.mul sa
  exact ⟨sa,lift hb,lift hc,lift hd⟩

theorem three_products_iff {A B C D : ℚ} (ha : 0 < A) (hc : 0 < C)
    (ad : A+D=2) (bc : B+C=2)
    (ab : IsSquare ((A+B)/2)) (cd : IsSquare ((C+D)/2))
    (ac : IsSquare ((A+C)/2)) (bd : IsSquare ((B+D)/2)) :
    (IsSquare (A*B) ∧ IsSquare (C*D) ∧ IsSquare (A*C)) ↔
      (IsSquare A ∧ IsSquare B ∧ IsSquare C ∧ IsSquare D) := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    have ratio {w : ℚ} (h : IsSquare (A*w)) : IsSquare (w/A) := by
      rw [show w/A=(A*w)/A^2 by field_simp]
      exact h.div (show IsSquare (A^2) from ⟨A,pow_two A⟩)
    have d : IsSquare (D/A) := by
      rw [show D/A=(C*D)/(A*C) by field_simp]
      exact h2.div h3
    exact common_class_splits ha ad bc ab cd ac bd (ratio h1) (ratio h3) d
  · rintro ⟨a,b,c,d⟩
    exact ⟨a.mul b,c.mul d,a.mul c⟩

#print axioms common_class_splits
#print axioms three_products_iff


end MagicSquareEdgeDescent
