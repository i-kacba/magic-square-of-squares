import MagicSquareResearch.WitnessPrimePowerGrid
import MagicSquareResearch.ThreePrimeResidualAuditRaw
import MagicSquareResearch.ThreePrimeResidualWeights
import MagicSquareResearch.CenterSmallPrimeGrid

/-! A simultaneous representation of the four physical displacements at p²qr. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter MagicSquares.Witness

/-- Entries are Gaussian exponents before subtracting the block multiplicity.
Conjugating each entire column puts the p-exponent in {0,1,2}. -/
structure Rows where
  P : Fin 4 → Fin 3
  Q : Fin 4 → Fin 3
  R : Fin 4 → Fin 3

def block (z : G) (n i : ℕ) := z^i * (star z)^(n-i)
def word (a b c : G) (i j k : ℕ) := block a 4 i * block b 2 j * block c 2 k
def Rows.col (M : Rows) (a b c : G) (j : Fin 4) := word a b c (M.P j) (M.Q j) (M.R j)
def Matches (M : Rows) (a b c : G) (x y : ℤ) := ∀ j,
  |directions x y j| = |offset (M.col a b c j)|

private theorem flipBlock (z : G) {n i : ℕ} (h : i≤n) :
    star (block z n i) = block z n (n-i) := by
  simp [block,star_mul,show n-(n-i)=i by omega]

private theorem flipWord (a b c : G) {i j k : ℕ} (hi : i≤4) (hj : j≤2) (hk : k≤2) :
    |offset (word a b c i j k)| = |offset (word a b c (4-i) (2-j) (2-k))| := by
  have H : star (word a b c i j k)=word a b c (4-i) (2-j) (2-k) := by
    simp only [word,star_mul,flipBlock a hi,flipBlock b hj,flipBlock c hk]
    ac_rfl
  rw [←H]
  simp [offset,←star_pow,Zsqrtd.im_star]

private theorem words3 {p q r e : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (ha : a.norm.natAbs=p) (hb : b.norm.natAbs=q) (hc : c.norm.natAbs=r) (he : e=p^2*q*r)
    {d : ℤ} {u v : ℕ} (hu : (u:ℤ)^2=(e:ℤ)^2+d) (hv : (v:ℤ)^2=(e:ℤ)^2-d) :
    ∃ i j k : Fin 3, |d| = |offset (word a b c i j k)| := by
  let L : List NormBlock := [(a,4),(b,2),(c,2)]
  have notPow {s t : ℕ} (h : s.Prime) (T : t.Prime) (ne : s≠t) :
      ¬s ∣ t^2 := fun z => ne ((Nat.prime_dvd_prime_iff_eq h T).mp (h.dvd_of_dvd_pow z))
  have split : splitBlocks L := by
    simp only [L,splitBlocks,blockNorm,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,ha,hb,hc]
    exact ⟨hp,fun z => (hp.dvd_mul.mp z).elim (notPow hp hq pq) (notPow hp hr pr), hq,notPow hq hr qr,hr,hr.not_dvd_one,trivial⟩
  have N : blockNorm L=e^2 := by simp [L,blockNorm,ha,hb,hc,he]; ring
  obtain ⟨w,hw,H⟩ := offset_mem_gaussian_products split N hu hv
  simp only [L,gaussianProducts,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_singleton] at hw
  obtain ⟨i,hi,_,⟨j,hj,_,⟨k,hk,_,rfl,rfl⟩,rfl⟩,rfl⟩ := hw
  have E : |d|=|offset (word a b c i j k)| := by
    simpa only [word,block,offset,pow_two,Int.natCast_natAbs,mul_one,mul_assoc] using
      congrArg (fun z : ℕ => (z:ℤ)) H.symm
  by_cases small : i<3
  · exact ⟨⟨i,small⟩,⟨j,by omega⟩,⟨k,by omega⟩,E⟩
  · exact ⟨⟨4-i,by omega⟩,⟨2-j,by omega⟩,⟨2-k,by omega⟩,
      E.trans (flipWord a b c (by omega) (by omega) (by omega))⟩

theorem block_norm (z : G) {n i : ℕ} (hi : i≤n) :
    normZ (block z n i) = normZ z ^ n := by
  rw [block,normZ_mul,normZ_pow,normZ_pow,normZ_star,←pow_add,show i+(n-i)=n by omega]

/-- A signed integer is the displacement of two squares about e² exactly
when its magnitude is represented by one of the oriented Gaussian words. -/
theorem oriented_pair_iff {p q r e : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (ha : a.norm.natAbs=p) (hb : b.norm.natAbs=q) (hc : c.norm.natAbs=r) (he : e=p^2*q*r) (d : ℤ) :
    (∃ u v : ℕ, (u:ℤ)^2=(e:ℤ)^2+d ∧ (v:ℤ)^2=(e:ℤ)^2-d) ↔
      ∃ i j k : Fin 3, |d|=|offset (word a b c i j k)| := by
  constructor
  · rintro ⟨u,v,U,V⟩; exact words3 hp hq hr pq pr qr ha hb hc he U V
  · rintro ⟨i,j,k,h⟩
    let w := word a b c i j k
    have N (z : G) : normZ z=(z.norm.natAbs:ℤ) := by rw [normZ_eq,GaussianInt.abs_natCast_norm]
    have n : normZ w=(e:ℤ)^2 := by
      dsimp only [w,word]
      rw [normZ_mul,normZ_mul,block_norm _ (by have := i.isLt; omega),
        block_norm _ (by have := j.isLt; omega),block_norm _ (by have := k.isLt; omega),N a,N b,N c,ha,hb,hc,he]
      push_cast; ring
    have P : (((w.re+w.im).natAbs:ℕ):ℤ)^2=(e:ℤ)^2+offset w := by
      rw [Int.natCast_natAbs,sq_abs,←n]; simp only [normZ,offset,pow_two,Zsqrtd.im_mul]; ring
    have M : (((w.re-w.im).natAbs:ℕ):ℤ)^2=(e:ℤ)^2-offset w := by
      rw [Int.natCast_natAbs,sq_abs,←n]; simp only [normZ,offset,pow_two,Zsqrtd.im_mul]; ring
    change |d|=|offset w| at h
    rcases abs_eq_abs.mp h with h|h
    · exact ⟨(w.re+w.im).natAbs,(w.re-w.im).natAbs,by rwa [h],by rwa [h]⟩
    · exact ⟨(w.re-w.im).natAbs,(w.re+w.im).natAbs,by rw [h]; simpa only [sub_eq_add_neg] using M,
        by rw [h,sub_neg_eq_add]; exact P⟩

private theorem abs_inj {m x y : ℤ} (h : (grid m x y).Injective2) :
    Function.Injective fun j => |directions x y j| := by
  let plus : Fin 4 → Fin 3 × Fin 3 := ![(0,0),(0,2),(2,1),(1,2)]
  let minus : Fin 4 → Fin 3 × Fin 3 := ![(2,2),(2,0),(0,1),(1,0)]
  have p (j) : grid m x y (plus j).1 (plus j).2=m+directions x y j := by
    fin_cases j <;> simp [grid,plus,directions] <;> ring
  have n (j) : grid m x y (minus j).1 (minus j).2=m-directions x y j := by
    fin_cases j <;> simp [grid,minus,directions] <;> ring
  have inj : Function.Injective plus := by decide
  have dis : ∀ i j, plus i ≠ minus j := by decide
  have eq {A B : Fin 3 × Fin 3} (v : grid m x y A.1 A.2=grid m x y B.1 B.2) : A=B :=
    Prod.ext (h v).1 (h v).2
  intro i j ij
  rcases abs_eq_abs.mp ij with H|H
  · exact inj (eq (by rw [p,p,H]))
  · exact (dis i j (eq (by rw [p,n,H,sub_eq_add_neg]))).elim

/-- Starts at a primitive full square. One fixed choice above each prime
represents all four columns, even when some directions are nonunits. -/
theorem grid_words {p q r e : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) :
    ∃ (a b c : G) (M : Rows), normZ a=p ∧ normZ b=q ∧ normZ c=r ∧ Matches M a b c x y ∧
      Function.Injective (fun j => |directions x y j|) := by
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  obtain ⟨a,ha⟩ := GlobalQuartet.gaussian_factor_exists p hp (primitive_center_prime_mod_four hp pe prim sq)
  obtain ⟨b,hb⟩ := GlobalQuartet.gaussian_factor_exists q hq (primitive_center_prime_mod_four hq qe prim sq)
  obtain ⟨c,hc⟩ := GlobalQuartet.gaussian_factor_exists r hr (primitive_center_prime_mod_four hr re prim sq)
  have col (j : Fin 4) : ∃ t u v : Fin 3, |directions x y j|=|offset (word a b c t u v)| := by
    obtain ⟨⟨_,u,hu⟩,⟨_,v,hv⟩⟩ := PrimeSlopes.integer_grid_pair sq j
    exact words3 hp hq hr pq pr qr ha hb hc he hu.symm hv.symm
  choose i j k h using col
  have N (z : G) : normZ z=(z.norm.natAbs:ℤ) := by rw [normZ_eq,GaussianInt.abs_natCast_norm]
  exact ⟨a,b,c,⟨i,j,k⟩,by rw [N,ha],by rw [N,hb],by rw [N,hc],h,abs_inj distinct⟩

#print axioms oriented_pair_iff
#print axioms grid_words
end ThreePrimeResidual.Physical
