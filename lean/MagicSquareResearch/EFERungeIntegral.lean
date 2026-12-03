import MagicSquareResearch.EFEPhaseTorus
import MagicSquareResearch.EFECoordinateAlgebra

/-! Clearing the four one-sided denominators of physical Gaussian phases. -/
namespace ThreePrimeResidual.EFERunge

open EFEPhaseFibers

/-- An element admitting a Gaussian numerator after multiplying by a power of d. -/
def Away (d : G) (z : K) : Prop := ∃ (n : ℕ) (u : G), z * emb (d^n) = emb u

theorem Away.integer (d u : G) : Away d (emb u) :=
  ⟨0,u,by simp⟩

private theorem extend {d : G} {z : K} {n : ℕ} {u : G}
    (h : z * emb (d^n)=emb u) (k : ℕ) :
    z * emb (d^(n+k))=emb (u*d^k) := by
  rw [pow_add,map_mul,←mul_assoc,h,map_mul]

theorem Away.add {d : G} {z w : K} (hz : Away d z) (hw : Away d w) : Away d (z+w) := by
  obtain ⟨n,u,U⟩ := hz
  obtain ⟨m,v,V⟩ := hw
  refine ⟨n+m,u*d^m+v*d^n,?_⟩
  rw [add_mul,map_add,extend U m,Nat.add_comm n m,extend V n]

theorem Away.mul {d : G} {z w : K} (hz : Away d z) (hw : Away d w) : Away d (z*w) := by
  obtain ⟨n,u,U⟩ := hz
  obtain ⟨m,v,V⟩ := hw
  refine ⟨n+m,u*v,?_⟩
  rw [pow_add,map_mul,map_mul,←U,←V]
  ring

theorem Away.pow {d : G} {z : K} (hz : Away d z) (n : ℕ) : Away d (z^n) := by
  induction n with
  | zero => simpa only [pow_zero,map_one] using Away.integer d 1
  | succ n ih => simpa only [pow_succ] using ih.mul hz

theorem Away.fraction {d v : G} (hv : v≠0) (hd : v∣d) (u : G) :
    Away d (emb u/emb v) := by
  obtain ⟨w,rfl⟩ := hd
  refine ⟨1,u*w,?_⟩
  rw [pow_one,map_mul,map_mul]
  field_simp [emb_ne hv]

private theorem glue {u v : G} {z : K} (cop : IsCoprime u v)
    {A B : G} (U : z*emb u=emb A) (V : z*emb v=emb B) :
    ∃ b : G, z=emb b := by
  obtain ⟨c,d,C⟩ := cop
  refine ⟨c*A+d*B,?_⟩
  calc z = z * emb (c*u+d*v) := by rw [C,map_one,mul_one]
       _ = emb c*(z*emb u)+emb d*(z*emb v) := by simp only [map_add,map_mul]; ring
       _ = emb (c*A+d*B) := by rw [U,V,map_add,map_mul,map_mul]

/-- At fixed d choose each of the two presentations independently before taking their gcd. -/
theorem remove_coprime_pair {u v d : G} {z : K} (cop : IsCoprime u v)
    (U : Away (u*d) z) (V : Away (v*d) z) : Away d z := by
  obtain ⟨n,A,ha⟩ := U
  obtain ⟨m,B,hb⟩ := V
  have P := extend ha m
  have Q := extend hb n
  rw [Nat.add_comm m n] at Q
  let k := n+m
  have h {w : G} : (z*emb (d^k))*emb (w^k)=z*emb ((w*d)^k) := by
    rw [mul_pow,map_mul]
    ring
  obtain ⟨b,H⟩ := glue (z:=z*emb (d^k)) ((cop.pow_left (m:=k)).pow_right (n:=k))
    ((h (w:=u)).trans P) ((h (w:=v)).trans Q)
  exact ⟨k,b,H⟩

private theorem phase_coprime {p : ℕ} {a : G} (hp : p.Prime) (po : p%2=1)
    (na : normZ a=p) : IsCoprime a (star a) := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have two : ¬(p:ℤ) ∣ 2 := by
    intro hd
    have d : p∣2 := by exact_mod_cast hd
    have E := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hp.ne_one
    omega
  have np := (EFECoordinateAlgebra.prime_norm_coords_nondvd hp na).1
  have cv : IsCoprime (p:ℤ) (2*a.re) := (pp.coprime_iff_not_dvd).mpr
    (fun h => (pp.dvd_mul.mp h).elim two np)
  obtain ⟨u,v,E⟩ := cv
  have n : (p:G)=a*star a := by rw [←Int.cast_natCast,←na,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have s : ((2*a.re:ℤ):G)=a+star a := by ext <;> simp <;> ring
  refine ⟨(u:G)*star a+v,v,?_⟩
  calc ((u:G)*star a+v)*a+(v:G)*star a = (u:G)*(a*star a)+(v:G)*(a+star a) := by ring
       _ = 1 := by rw [←n,←s]; exact_mod_cast E

/-- Four one-sided Laurent formulas at the two distinct prime norms force
a Gaussian integer. The pole orders can be different in all four formulas. -/
theorem four_charts {a c : G} {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (ro : r%2=1) (na : normZ a=p) (nc : normZ c=r) {z : K}
    (xp : Away (star a*(r:G)) z) (xm : Away (a*(r:G)) z)
    (yp : Away (star c*(p:G)) z) (ym : Away (c*(p:G)) z) : ∃ h : G, z=emb h := by
  obtain ⟨n,A,U⟩ := remove_coprime_pair (phase_coprime hp po na) xm xp
  obtain ⟨m,B,V⟩ := remove_coprime_pair (phase_coprime hr ro nc) ym yp
  have np : IsCoprime (r:ℤ) (p:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa using (Nat.coprime_primes hr hp).mpr pr.symm)
  have co : IsCoprime (r:G) (p:G) := by simpa using np.map (Int.castRingHom G)
  exact glue ((co.pow_left (m:=n)).pow_right (n:=m)) U V

#print axioms four_charts
end ThreePrimeResidual.EFERunge
