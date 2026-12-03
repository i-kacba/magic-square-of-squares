import MagicSquareResearch.GlobalQuartetGrid
import MagicSquareResearch.ThreePrimeStageTwoQuotient

/-! Exact two-prime Gaussian words for the four offsets of a primitive grid. -/
namespace TwoPrimeCenter

open MagicSquareCenter ThreePrimeResidual
open MagicSquares.Witness

def block (z : G) (k i : ℕ) : G := z^i*(star z)^(2*k-i)

def Regular (k i : ℕ) : Prop := i=0 ∨ i=2*k

theorem block_norm {z : G} {p : ℕ} (h : normZ z=p) (k : ℕ) {i : ℕ} (hi : i≤2*k) :
    normZ (block z k i)=(p:ℤ)^(2*k) := by
  rw [block,normZ_mul,normZ_pow,normZ_pow,normZ_star,h,←pow_add]
  rw [show i+(2*k-i)=2*k by omega]

theorem block_regular {z : G} {k i : ℕ} (h : Regular k i) :
    block z k i=z^(2*k) ∨ block z k i=star (z^(2*k)) := by
  rcases h with rfl|rfl
  · right
    simp [block,star_pow]
  · left
    simp [block]

private theorem norm_cast {z : G} {p : ℕ} (h : z.norm.natAbs=p) : normZ z=p := by
  simpa only [normZ_eq,GaussianInt.abs_natCast_norm] using congrArg (fun n : ℕ => (n:ℤ)) h

theorem norm_factor {z : G} {p : ℕ} (h : normZ z=p) : (p:G)=z*star z := by
  have E : (p:ℤ)=z.norm := by rw [←normZ_eq,h]
  rw [←Int.cast_natCast,E,Zsqrtd.norm_eq_mul_conj]

theorem block_exception {z : G} {p k i : ℕ} (hz : normZ z=p)
    (hi : i≤2*k) (h : ¬ Regular k i) : (p:G)∣block z k i := by
  have a : i≠0 := fun h' => h (Or.inl h')
  have b : 2*k-i≠0 := by
    intro h'
    exact h (Or.inr (by omega))
  rw [norm_factor hz,block]
  exact mul_dvd_mul (dvd_pow_self _ a) (dvd_pow_self _ b)

private theorem unit_square {z : G} (h : z.norm.natAbs=1) : PM (z^2) 1 := by
  obtain ⟨r,t⟩ := z
  have H := norm_cast h
  change r^2+t^2=(1:ℤ) at H
  have R : |r|≤1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg t])
  have T : |t|≤1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg r])
  rcases Int.abs_le_one_iff.mp R with rfl|rfl|rfl <;>
    rcases Int.abs_le_one_iff.mp T with rfl|rfl|rfl <;> norm_num at H <;> unfold PM <;> decide

private theorem factor_pair {w a b : G} {p q k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (na : a.norm.natAbs=p) (nb : b.norm.natAbs=q)
    (hw : w.norm.natAbs=p^(2*k)*q^(2*l)) :
    ∃ i≤2*k, ∃ j≤2*l, |offset w|=|offset (block a k i*block b l j)| := by
  have not_dvd : ¬p∣q^(2*l) := by
    intro h
    exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  obtain ⟨i,hi,z,nz,wz⟩ := gaussian_prime_block hp na not_dvd hw
  obtain ⟨j,hj,t,nt,zt⟩ := gaussian_prime_block hq nb hq.not_dvd_one
    (by simpa only [mul_one] using nz : z.norm.natAbs=q^(2*l)*1)
  have W : w=(block a k i*block b l j)*t := by
    rw [wz,zt,block,block]
    ac_rfl
  refine ⟨i,hi,j,hj,?_⟩
  rw [offset,offset,W,mul_pow]
  rcases unit_square nt with hc|hc
  · simp [hc]
  · simp only [hc,mul_neg,mul_one,Zsqrtd.im_neg,abs_neg]

private def plusCell : Fin 4 → Fin 3 × Fin 3 := ![(0,0),(0,2),(2,1),(1,2)]
private def minusCell : Fin 4 → Fin 3 × Fin 3 := ![(2,2),(2,0),(0,1),(1,0)]

private theorem grid_pairs {e : ℕ} {a b : ℤ}
    (hi : (grid ((e:ℤ)^2) a b).Injective2)
    (hs : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    (∀ j, directions a b j≠0) ∧ Function.Injective (fun j => |directions a b j|) ∧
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
  refine ⟨?_,?_,?_⟩
  · intro j hz
    exact apart j j (same (by rw [pos,neg,hz,add_zero,sub_zero]))
  · intro i j h
    rcases abs_eq_abs.mp h with H|H
    · exact inj (same (by rw [pos,pos,H]))
    · exact (apart i j (same (by rw [pos,neg,H,sub_eq_add_neg]))).elim
  · intro j
    obtain ⟨u,hu⟩ := (hs (plusCell j).1 (plusCell j).2).2
    obtain ⟨v,hv⟩ := (hs (minusCell j).1 (minusCell j).2).2
    exact ⟨u,v,hu.symm.trans (pos j),hv.symm.trans (neg j)⟩

structure Encoding (p q k l : ℕ) (x y : ℤ) where
  a : G
  b : G
  pIndex : Fin 4 → ℕ
  qIndex : Fin 4 → ℕ
  na : normZ a=p
  nb : normZ b=q
  p4 : p%4=1
  q4 : q%4=1
  pk : ∀ j, pIndex j≤2*k
  ql : ∀ j, qIndex j≤2*l
  fits : ∀ j, |offset (block a k (pIndex j)*block b l (qIndex j))|=|directions x y j|
  nz : ∀ j, directions x y j≠0
  distinct : Function.Injective (fun j => |directions x y j|)
  pOne : ∀ i j, ¬Regular k (pIndex i) → ¬Regular k (pIndex j) → i=j
  qOne : ∀ i j, ¬Regular l (qIndex i) → ¬Regular l (qIndex j) → i=j

def Encoding.swap {p q k l : ℕ} {x y : ℤ} (S : Encoding p q k l x y) :
    Encoding q p l k x y :=
  ⟨S.b,S.a,S.qIndex,S.pIndex,S.nb,S.na,S.q4,S.p4,S.ql,S.pk,
    fun j => by simpa only [mul_comm] using S.fits j,S.nz,S.distinct,S.qOne,S.pOne⟩

def Encoding.word {p q k l : ℕ} {x y : ℤ} (S : Encoding p q k l x y) (j : Fin 4) :=
  block S.a k (S.pIndex j)*block S.b l (S.qIndex j)

private theorem offset_dvd {p : ℕ} {w : G} (h : (p:G)∣w) : (p:ℤ)∣offset w := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨(p:ℤ)*(z^2).im,?_⟩
  rw [offset,mul_pow,←Int.cast_natCast,←Int.cast_pow,
    Zsqrtd.im_mul,Zsqrtd.im_intCast,Zsqrtd.re_intCast,zero_mul,add_zero]
  ring

/-- Each column comes from the same two Gaussian prime generators. Every
nonextreme allocation puts its rational prime into the actual offset. -/
theorem encode_grid {p q k l : ℕ} {x y : ℤ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (hk : k≠0) (hl : l≠0)
    (I : (grid (((p^k*q^l:ℕ):ℤ)^2) x y).Injective2)
    (S : ∀ i j, PositiveSquare (grid (((p^k*q^l:ℕ):ℤ)^2) x y i j))
    (P : Primitive (grid (((p^k*q^l:ℕ):ℤ)^2) x y)) :
    Nonempty (Encoding p q k l x y) := by
  let e := p^k*q^l
  have pd : p∣e := dvd_mul_of_dvd_left (dvd_pow_self _ hk) _
  have qd : q∣e := dvd_mul_of_dvd_right (dvd_pow_self _ hl) _
  have p4 := primitive_center_prime_mod_four hp pd P S
  have q4 := primitive_center_prime_mod_four hq qd P S
  obtain ⟨a,na⟩ := GlobalQuartet.gaussian_factor_exists p hp p4
  obtain ⟨b,nb⟩ := GlobalQuartet.gaussian_factor_exists q hq q4
  obtain ⟨nz,uniq,pairs⟩ := grid_pairs I S
  have all (j : Fin 4) : ∃ i≤2*k, ∃ t≤2*l,
      |offset (block a k i*block b l t)|=|directions x y j| := by
    obtain ⟨u,v,hu,hv⟩ := pairs j
    obtain ⟨w,W,hw⟩ := GlobalQuartet.square_pair_integer hu hv
    have N : w.norm.natAbs=p^(2*k)*q^(2*l) := by
      rw [W,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 2 k,Nat.mul_comm 2 l]
    obtain ⟨i,hi,t,ht,f⟩ := factor_pair hp hq pq na nb N
    exact ⟨i,hi,t,ht,f.symm.trans (by rw [offset,pow_two,hw])⟩
  choose i pi t qi F using all
  have div {s : ℕ} {w : G} {j : Fin 4} (eq : |offset w|=|directions x y j|)
      (dv : (s:G)∣w) : (s:ℤ)∣directions x y j := by
    have H := offset_dvd dv
    rcases abs_eq_abs.mp eq with E|E
    · rwa [E] at H
    · exact dvd_neg.mp (E ▸ H)
  refine ⟨⟨a,b,i,t,norm_cast na,norm_cast nb,p4,q4,pi,qi,F,nz,uniq,?_,?_⟩⟩
  · intro u v U V
    by_contra uv
    apply no_two_directions hp (by omega) uv (primitive_center_prime_not_dvd_both_offsets P hp pd)
    exact ⟨div (F u) (dvd_mul_of_dvd_left (block_exception (norm_cast na) (pi u) U) _),
      div (F v) (dvd_mul_of_dvd_left (block_exception (norm_cast na) (pi v) V) _)⟩
  · intro u v U V
    by_contra uv
    apply no_two_directions hq (by omega) uv (primitive_center_prime_not_dvd_both_offsets P hq qd)
    exact ⟨div (F u) (dvd_mul_of_dvd_right (block_exception (norm_cast nb) (qi u) U) _),
      div (F v) (dvd_mul_of_dvd_right (block_exception (norm_cast nb) (qi v) V) _)⟩

#print axioms encode_grid
end TwoPrimeCenter
