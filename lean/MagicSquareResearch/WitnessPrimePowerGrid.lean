import MagicSquareResearch.WitnessPrimePowerRecovery
import MagicSquareResearch.WitnessExceptionalPrime
import MagicSquareResearch.WitnessDescent
import MagicSquareResearch.GlobalQuartetFactors
import MagicSquareResearch.ResidueBranches

/-! From a primitive nine-square grid to the two finite inverse tests. -/

namespace ThreePrimeResidual.FullPrime

open MagicSquareCenter MagicSquares.Witness

def SquaredWord (blocks : List NormBlock) (z : G) : Prop :=
  ∃ w ∈ gaussianProducts blocks, z = w^2

private theorem product_star {blocks : List NormBlock} {z : G}
    (hz : z ∈ gaussianProducts blocks) : star z ∈ gaussianProducts blocks := by
  induction blocks generalizing z with
  | nil =>
    simp [gaussianProducts] at hz
    simp [gaussianProducts,hz]
  | cons head rest ih =>
    obtain ⟨b,n⟩ := head
    simp only [gaussianProducts,List.mem_flatMap,List.mem_range,List.mem_map] at hz ⊢
    obtain ⟨i,hi,w,hw,rfl⟩ := hz
    refine ⟨n-i,by omega,star w,ih hw,?_⟩
    simp [star_mul,star_pow,show n-(n-i)=i by omega,mul_comm,mul_assoc]

private theorem product_norm {blocks : List NormBlock} {z : G}
    (hz : z ∈ gaussianProducts blocks) : normZ z = (blockNorm blocks : ℤ) := by
  induction blocks generalizing z with
  | nil =>
    simp [gaussianProducts] at hz
    simp [hz,normZ_eq,blockNorm]
  | cons head rest ih =>
    obtain ⟨b,n⟩ := head
    simp only [gaussianProducts,List.mem_flatMap,List.mem_range,List.mem_map] at hz
    obtain ⟨i,hi,w,hw,rfl⟩ := hz
    have hb : normZ b = (b.norm.natAbs : ℤ) := by rw [normZ_eq,GaussianInt.abs_natCast_norm]
    rw [normZ_mul,normZ_mul,normZ_pow,normZ_pow,normZ_star,hb,ih hw,←pow_add,
      show i+(n-i)=n by omega]
    simp [blockNorm]

private theorem word_norm {blocks : List NormBlock} {m : ℕ} (hm : blockNorm blocks=m^2)
    {z : G} (hz : SquaredWord blocks z) : normZ z=(m:ℤ)^4 := by
  obtain ⟨w,hw,rfl⟩ := hz
  rw [normZ_pow,product_norm hw,hm,Nat.cast_pow,←pow_mul]

private theorem word_odd {blocks : List NormBlock} {m : ℕ} (hm : blockNorm blocks=m^2)
    (odd : Odd m) {z : G} (hz : SquaredWord blocks z) : z.re%2=1 := by
  obtain ⟨w,hw,rfl⟩ := hz
  have H := product_norm hw
  rw [hm] at H
  have h : Odd (normZ w) := by
    rw [H]
    obtain ⟨n,hn⟩ := (show Odd (m^2) from odd.pow)
    exact ⟨(n:ℤ),by exact_mod_cast hn⟩
  obtain ⟨n,hn⟩ := h
  apply Int.odd_iff.mp
  refine ⟨n-w.im^2,?_⟩
  simp [pow_two,Zsqrtd.re_mul]
  unfold normZ at hn
  linarith only [hn]

theorem rational_square_divides_offset {q : ℕ} {w : G} (h : (q:G) ∣ w) :
    (q:ℤ)^2 ∣ offset w := by
  obtain ⟨v,hv⟩ := h
  refine ⟨(v^2).im,?_⟩
  rw [offset,hv,mul_pow,←Nat.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_natCast,
    Zsqrtd.im_natCast,zero_mul,add_zero,Nat.cast_pow]

theorem opposite_block_assignment {blocks : List NormBlock} {m q k u v : ℕ} {d : ℤ} {b : G}
    (hs : splitBlocks blocks) (hm : blockNorm blocks=m^2)
    (hq : q.Prime) (cop : ¬q ∣ m) (hn : b.norm.natAbs=q)
    (hu : (u:ℤ)^2=((m*q^k:ℕ):ℤ)^2+d) (hv : (v:ℤ)^2=((m*q^k:ℕ):ℤ)^2-d) :
    ∃ i ≤ 2*k, ∃ w ∈ gaussianProducts blocks,
      PM d (offset (b^i*(star b)^(2*k-i)*w)) := by
  have tail : ¬q ∣ blockNorm blocks := by
    rw [hm]
    exact fun h => cop (hq.dvd_of_dvd_pow h)
  have split : splitBlocks ((b,2*k)::blocks) := ⟨hn.symm ▸ hq,hn.symm ▸ tail,hs⟩
  have norm : blockNorm ((b,2*k)::blocks)=(m*q^k)^2 := by
    change b.norm.natAbs^(2*k)*blockNorm blocks=_
    rw [hn,hm,mul_pow,show 2*k=k*2 by omega,pow_mul,mul_comm]
  obtain ⟨F,hF,imag⟩ := offset_mem_gaussian_products split norm hu hv
  simp only [gaussianProducts,List.mem_flatMap,List.mem_range,List.mem_map] at hF
  obtain ⟨i,hi,w,hw,rfl⟩ := hF
  refine ⟨i,by omega,w,hw,abs_eq_abs.mp ?_⟩
  simpa only [Int.natCast_natAbs,offset,pow_two] using
    congrArg (fun x : ℕ => (x:ℤ)) imag.symm

private theorem negative_projection (b w : G) (k : ℕ) :
    offset ((star b)^(2*k)*w) = proj (b^(4*k)) (w^2) := by
  simp only [offset,proj,mul_pow,star_pow,←pow_mul]
  rw [show (2*k)*2=4*k by omega]

private theorem conjugate_offset (w : G) : offset (star w) = -offset w := by
  simp only [offset,←star_pow,Zsqrtd.im_star]

theorem opposite_unit_word {blocks : List NormBlock} {m q k u v : ℕ} {d : ℤ} {b : G}
    (hs : splitBlocks blocks) (hm : blockNorm blocks=m^2)
    (hq : q.Prime) (cop : ¬q ∣ m) (hn : b.norm.natAbs=q)
    (hu : (u:ℤ)^2=((m*q^k:ℕ):ℤ)^2+d) (hv : (v:ℤ)^2=((m*q^k:ℕ):ℤ)^2-d)
    (unit : ¬(q:ℤ) ∣ d) :
    ∃ z, SquaredWord blocks z ∧ PM d (proj (b^(4*k)) z) := by
  obtain ⟨i,hi,w,hw,link⟩ := opposite_block_assignment hs hm hq cop hn hu hv
  have extreme : i=0 ∨ i=2*k := by
    by_contra! h
    have split : (q:G)=b*star b := by
      rw [←hn,←Int.cast_natCast,GaussianInt.abs_natCast_norm,Zsqrtd.norm_eq_mul_conj]
    have dvd : (q:G) ∣ b^i*(star b)^(2*k-i)*w := by
      rw [split]
      exact (mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))).trans
        (dvd_mul_right _ _)
    have hdvd := (dvd_pow_self (q:ℤ) (by decide : (2:ℕ)≠0)).trans
      (rational_square_divides_offset dvd)
    apply unit
    rcases link with link | link <;> rw [link]
    · exact hdvd
    · exact dvd_neg.mpr hdvd
  rcases extreme with rfl | rfl
  · refine ⟨w^2,⟨w,hw,rfl⟩,?_⟩
    simpa [negative_projection] using link
  · refine ⟨(star w)^2,⟨star w,product_star hw,rfl⟩,?_⟩
    have H := conjugate_offset (b^(2*k)*w)
    rw [star_mul,star_pow,mul_comm (star w),negative_projection] at H
    simp only [Nat.sub_self,pow_zero,mul_one] at link
    rw [H]
    rcases link with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h

private def timesLeft {R : Type*} [Add R] (twice : Bool) (x : R) : R :=
  if twice then x+x else x

private def Relation (twice : Bool) (x y z : ℤ) : Prop :=
  ∃ s t : Bool, timesLeft twice x + signed s y + signed t z = 0

private def error (twice s t : Bool) (x y z : G) : G :=
  timesLeft twice x + signed s y + signed t z

/-- The first word has coefficient 2 for a corner exception and 1 for an edge
exception. Only distinct words are required in the computational search. -/
def Recovered (blocks : List NormBlock) (g : G) (q k : ℕ) (twice : Bool) : Prop :=
  ∃ x y z, SquaredWord blocks x ∧ SquaredWord blocks y ∧ SquaredWord blocks z ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∃ s t : Bool,
      let S := error twice s t x y z
      S ≠ 0 ∧ proj (g^(4*k)) S = 0 ∧ primitiveNorm S = (q^k)^4

private theorem relation_pm {twice : Bool} {a b c x y z : ℤ}
    (ha : PM a x) (hb : PM b y) (hc : PM c z) (rel : Relation twice a b c) :
    Relation twice x y z := by
  obtain ⟨s,t,hr⟩ := rel
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rw [ha,hb,hc] at hr <;> cases s <;> cases t <;> cases twice <;>
    simp [Relation,timesLeft,signed,Bool.exists_bool] at hr ⊢ <;> omega

private theorem distinct_words {B x y : G} {a b : ℤ} (h : |a| ≠ |b|)
    (hx : PM a (proj B x)) (hy : PM b (proj B y)) : x ≠ y := by
  rintro rfl
  exact h ((abs_eq_abs.mpr hx).trans (abs_eq_abs.mpr hy).symm)

private theorem projection_add (B X Y : G) :
    proj B (X+Y) = proj B X + proj B Y := by simp [proj,mul_add,Zsqrtd.im_add]

private theorem projection_signed (B X : G) (s : Bool) :
    proj B (signed s X) = signed s (proj B X) := by
  cases s <;> simp [signed,proj,mul_neg,Zsqrtd.im_neg]

private theorem abs_signed (s : Bool) (x : ℤ) : |signed s x| = |x| := by
  cases s <;> simp [signed]

private theorem norm_signed (s : Bool) (z : G) : normZ (signed s z) = normZ z := by
  cases s <;> simp [signed,normZ,Zsqrtd.re_neg,Zsqrtd.im_neg]

private theorem recover_relation {blocks : List NormBlock} {m q k : ℕ} {g : G}
    (hm : blockNorm blocks=m^2) (hmOdd : Odd m) (hq : q.Prime) (hqOdd : q%2=1)
    (hn : normZ g=q) {twice : Bool} {a b c : ℤ} (rel : Relation twice a b c)
    (hab : |a|≠|b|) (hac : |a|≠|c|) (hbc : |b|≠|c|)
    {x y z : G} (wx : SquaredWord blocks x) (wy : SquaredWord blocks y)
    (wz : SquaredWord blocks z)
    (hx : PM a (proj (g^(4*k)) x)) (hy : PM b (proj (g^(4*k)) y))
    (hz : PM c (proj (g^(4*k)) z)) : Recovered blocks g q k twice := by
  obtain ⟨s,t,rel⟩ := relation_pm hx hy hz rel
  let S := error twice s t x y z
  have par : proj (g^(4*k)) S=0 := by
    cases twice <;> simpa [S,error,timesLeft,projection_add,projection_signed] using rel
  have sne : S ≠ 0 := by
    intro zero
    cases twice
    · have X := word_odd hm hmOdd wx
      have Y := word_odd hm hmOdd wy
      have Z := word_odd hm hmOdd wz
      have E := congrArg Zsqrtd.re zero
      cases s <;> cases t <;>
        simp [S,error,timesLeft,signed,Zsqrtd.re_add,Zsqrtd.re_neg,Zsqrtd.re_zero] at E <;> omega
    · have eq := Exceptional.midpoint_collision
        ((norm_signed s y).trans ((word_norm hm wy).trans (word_norm hm wx).symm))
        ((norm_signed t z).trans ((word_norm hm wz).trans (word_norm hm wx).symm))
        (show x+x+signed s y+signed t z=0 from zero)
      have E := congrArg (fun u : G => |proj (g^(4*k)) u|) eq
      simp only [projection_signed,abs_signed] at E
      exact hbc ((abs_eq_abs.mpr hy).trans (E.trans (abs_eq_abs.mpr hz).symm))
  exact ⟨x,y,z,wx,wy,wz,distinct_words hab hx hy,distinct_words hac hx hz,
    distinct_words hbc hy hz,s,t,sne,par,recover_prime_power hq hqOdd hn sne par⟩

private def plusCell : Fin 4 → Fin 3 × Fin 3 := ![(0,0),(0,2),(2,1),(1,2)]
private def minusCell : Fin 4 → Fin 3 × Fin 3 := ![(2,2),(2,0),(0,1),(1,0)]

private theorem grid_pairs {e : ℕ} {a b : ℤ} (hi : (grid ((e:ℤ)^2) a b).Injective2)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    Function.Injective (fun j => |directions a b j|) ∧
    ∀ j, ∃ u v : ℕ, (u:ℤ)^2=(e:ℤ)^2+directions a b j ∧
      (v:ℤ)^2=(e:ℤ)^2-directions a b j := by
  let G := grid ((e:ℤ)^2) a b
  have pos (j) : G (plusCell j).1 (plusCell j).2=(e:ℤ)^2+directions a b j := by
    fin_cases j <;> simp [G,grid,plusCell,directions] <;> ring
  have neg (j) : G (minusCell j).1 (minusCell j).2=(e:ℤ)^2-directions a b j := by
    fin_cases j <;> simp [G,grid,minusCell,directions] <;> ring
  have apart : ∀ i j, plusCell i ≠ minusCell j := by decide
  have inj : Function.Injective plusCell := by decide
  have same {x y : Fin 3 × Fin 3} (h : G x.1 x.2=G y.1 y.2) : x=y :=
    Prod.ext (hi h).1 (hi h).2
  constructor
  · intro i j h
    rcases abs_eq_abs.mp h with H|H
    · exact inj (same (by rw [pos,pos,H]))
    · exact (apart i j (same (by rw [pos,neg,H,sub_eq_add_neg]))).elim
  · intro j
    obtain ⟨u,hu⟩ := (hs (plusCell j).1 (plusCell j).2).2
    obtain ⟨v,hv⟩ := (hs (minusCell j).1 (minusCell j).2).2
    exact ⟨u,v,hu.symm.trans (pos j),hv.symm.trans (neg j)⟩

/-- Every primitive positive distinct grid in this factored center family
produces a recovered fourth root. No requirement at other primes is imposed
on the three unit offsets, and the fourth offset may have any interior weight. -/
theorem primitive_grid_inverse {blocks : List NormBlock} {m q k : ℕ} {a b : ℤ}
    (hsplit : splitBlocks blocks) (hm : blockNorm blocks=m^2)
    (hq : q.Prime) (cop : ¬q ∣ m) (hk : k ≠ 0)
    (hi : (grid (((m*q^k:ℕ):ℤ)^2) a b).Injective2)
    (hs : ∀ i j, PositiveSquare (grid (((m*q^k:ℕ):ℤ)^2) a b i j))
    (prim : Primitive (grid (((m*q^k:ℕ):ℤ)^2) a b)) :
    ∃ g : G, g.norm.natAbs=q ∧
      (Recovered blocks g q k false ∨ Recovered blocks g q k true) := by
  have pe : q ∣ m*q^k := dvd_mul_of_dvd_right (dvd_pow_self _ hk) _
  have split := primitive_center_prime_mod_four hq pe prim hs
  have odd : q%2=1 := by omega
  obtain ⟨g,hn⟩ := GlobalQuartet.gaussian_factor_exists q hq split
  refine ⟨g,hn,?_⟩
  let D := directions a b
  have ⟨distinct,pairs⟩ := grid_pairs hi hs
  have unit (i : Fin 4) (h : ¬(q:ℤ) ∣ D i) :
      ∃ z, SquaredWord blocks z ∧ PM (D i) (proj (g^(4*k)) z) := by
    obtain ⟨u,v,hu,hv⟩ := pairs i
    exact opposite_unit_word hsplit hm hq cop hn hu hv h
  have only (i j : Fin 4) (hne : i≠j) (h : (q:ℤ) ∣ D i) : ¬(q:ℤ) ∣ D j :=
    fun other => no_two_directions hq (by omega) hne
      (primitive_center_prime_not_dvd_both_offsets prim hq pe) ⟨h,other⟩
  have build (twice : Bool) (i j l : Fin 4) (hij : i≠j) (hil : i≠l) (hjl : j≠l)
      (ui : ¬(q:ℤ) ∣ D i) (uj : ¬(q:ℤ) ∣ D j) (ul : ¬(q:ℤ) ∣ D l)
      (r : Relation twice (D i) (D j) (D l)) : Recovered blocks g q k twice := by
    obtain ⟨x,wx,hx⟩ := unit i ui
    obtain ⟨y,wy,hy⟩ := unit j uj
    obtain ⟨z,wz,hz⟩ := unit l ul
    have norm : normZ g=(q:ℤ) := by
      rw [normZ_eq,←GaussianInt.abs_natCast_norm,hn]
    exact recover_relation hm (Nat.odd_mul.mp (primitive_center_odd prim hs)).1 hq odd norm r
      (fun h => hij (distinct h)) (fun h => hil (distinct h)) (fun h => hjl (distinct h))
      wx wy wz hx hy hz
  by_cases ha : (q:ℤ) ∣ D 0
  · right
    apply build true 1 2 3 (by decide) (by decide) (by decide)
      (only 0 1 (by decide) ha) (only 0 2 (by decide) ha) (only 0 3 (by decide) ha)
    exact ⟨true,false,by simp [D,directions,timesLeft,signed]; ring⟩
  by_cases hb : (q:ℤ) ∣ D 1
  · right
    apply build true 0 2 3 (by decide) (by decide) (by decide)
      ha (only 1 2 (by decide) hb) (only 1 3 (by decide) hb)
    exact ⟨true,true,by simp [D,directions,timesLeft,signed]; ring⟩
  left
  by_cases hc : (q:ℤ) ∣ D 2
  · apply build false 0 1 3 (by decide) (by decide) (by decide) ha hb
      (only 2 3 (by decide) hc)
    exact ⟨true,true,by simp [D,directions,timesLeft,signed]; ring⟩
  · apply build false 0 1 2 (by decide) (by decide) (by decide) ha hb hc
    exact ⟨false,true,by simp [D,directions,timesLeft,signed]⟩

#print axioms opposite_block_assignment
#print axioms rational_square_divides_offset
#print axioms opposite_unit_word
#print axioms primitive_grid_inverse

end ThreePrimeResidual.FullPrime
