import MagicSquareResearch.ThreePrimeBinaryCoherence
import MagicSquareResearch.ThreePrimeBinaryOrbit

/-! From the four displacements of the primitive grid to a physical orbit. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

def projected (M : Rows) (j : Fin 4) := index (binaryMatrix M j)

private theorem projected_abs {M : Rows} (h : BalancedExtreme M) (a b c : G) (j : Fin 4) :
    |offset (value ![a^2,b,c] (unpack (projected M j)))|=|offset (M.col a b c j)| := by
  rw [←real_word h]
  rcases projection (binaryMatrix M j) with H|H <;> unfold projected <;> rw [H]
  rw [flip_value]
  simp [offset,←star_pow,Zsqrtd.im_star]

private theorem keeps_star (v : Vector) (i : Fin 3) : unpack (index v) i=1 ↔ v i=1 := by
  rcases projection v with h|h <;> rw [h]
  have C : ∀ d : Digit, complement d=1 ↔ d=1 := by decide
  exact C _

private theorem conditions (w : Fin 4 → K) (nonzero : ∀ j, w j≠0)
    (inj : Function.Injective w) (sh : ∀ i, AtMostOne (fun j => unpack (w j) i=1))
    (starred : ∃ j i, unpack (w j) i=1) (frust : ∀ o, ¬Coherent (fun j => unpack (w j)) o) :
    accepted (w 0) (w 1) (w 2) (w 3)=true := by
  have bal : ∀ a b : K, (balancedMask a &&& balancedMask b)=0 ↔
      ∀ i : Fin 3, unpack a i=1 → unpack b i≠1 := by decide +kernel
  have has : ∀ a : K, 0<balancedMask a ↔ ∃ i : Fin 3, unpack a i=1 := by decide +kernel
  have sep (i j : Fin 4) (ne : i≠j) := (bal (w i) (w j)).mpr
    (fun l hi hj => ne (sh l i j hi hj))
  have triple : ∀ a b c : K, (orientationMask a &&& orientationMask b &&& orientationMask c)=0 ↔
      ¬∃ s : Fin 4, compatible s (unpack a) ∧ compatible s (unpack b) ∧ compatible s (unpack c) := by
    decide +kernel
  have tr (o : Fin 4) := (triple (w (retained o 0)) (w (retained o 1)) (w (retained o 2))).mpr (by
    rintro ⟨s,a,b,c⟩
    exact frust o ⟨s,by intro k; fin_cases k <;> assumption⟩)
  obtain ⟨j,l,L⟩ := starred
  have hn := (has (w j)).mpr ⟨l,L⟩
  have totalPos : balancedMask (w 0)+balancedMask (w 1)+balancedMask (w 2)+balancedMask (w 3)≠0 := by
    fin_cases j <;> first | change 0<balancedMask (w 0) at hn; omega | change 0<balancedMask (w 1) at hn; omega | change 0<balancedMask (w 2) at hn; omega | change 0<balancedMask (w 3) at hn; omega
  have diff (i j : Fin 4) (ne : i≠j) : w i≠w j := fun h => ne (inj h)
  have notInvalid : ¬(w 0=0 ∨ w 1=0 ∨ w 2=0 ∨ w 3=0 ∨ w 0=w 1 ∨ w 0=w 2 ∨ w 0=w 3 ∨ w 1=w 2 ∨ w 1=w 3 ∨ w 2=w 3) := by
    simp [nonzero,diff]
  have noOverlap : ¬(balancedMask (w 0)+balancedMask (w 1)+balancedMask (w 2)+balancedMask (w 3)=0 ∨
      (balancedMask (w 0) &&& balancedMask (w 1))≠0 ∨ (balancedMask (w 0) &&& balancedMask (w 2))≠0 ∨
      (balancedMask (w 0) &&& balancedMask (w 3))≠0 ∨ (balancedMask (w 1) &&& balancedMask (w 2))≠0 ∨
      (balancedMask (w 1) &&& balancedMask (w 3))≠0 ∨ (balancedMask (w 2) &&& balancedMask (w 3))≠0) := by
    simp only [totalPos,sep 0 1 (by decide),sep 0 2 (by decide),sep 0 3 (by decide),
      sep 1 2 (by decide),sep 1 3 (by decide),sep 2 3 (by decide),ne_self_iff_false,or_self,not_false_eq_true]
  simp only [accepted,if_neg notInvalid,if_neg noOverlap,Id.run_pure]
  exact decide_eq_true ⟨tr 3,tr 2,tr 1,tr 0⟩

/-- Every binary realization of the primitive grid gives a named switching class
with the same unordered corner pair and the same unordered edge pair. -/
theorem physical_split {e p q r : ℕ} (he : e=p^2*q*r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} {M : Rows} (ha : normZ a=p) (hb : normZ b=q) (hc : normZ c=r)
    (matchD : Matches M a b c x y) (binary : BalancedExtreme M) :
    NamedOrbit (projected M) := by
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have odd {k : ℕ} (h : k.Prime) (d : k∣e) : k%2=1 := by
    have := primitive_center_prime_mod_four h d prim sq; omega
  have B := actual_blocks hp hq hr pq pr qr (odd hp pe) (odd hq qe) (odd hr re) ha hb hc
  let w := projected M
  let A : Fin 3 → G := ![a^2,b,c]
  let V := fun j => unpack (w j)
  let W := fun j => value A (V j)
  have S (j) : |offset (W j)|=|directions x y j| :=
    (projected_abs binary a b c j).trans (matchD j).symm
  have Fit : Fits W x y := ⟨Or.inl ⟨S 0,S 1⟩,Or.inl ⟨S 2,S 3⟩⟩
  obtain ⟨nz,absinj⟩ := MagicNumbers.magnitudes_of_fits distinct Fit
  apply orbit_complete
  apply conditions w
  · intro j hz
    apply nz j
    have zero (u v t : G) : offset (value ![u,v,t] (unpack 0))=0 := by
      change offset ((u*star u)*(v*star v)*(t*star t))=0
      rw [←Zsqrtd.norm_eq_mul_conj,←Zsqrtd.norm_eq_mul_conj,←Zsqrtd.norm_eq_mul_conj]
      change (((u.norm:G)*(v.norm:G)*(t.norm:G))^2).im=0
      rw [←Int.cast_mul,←Int.cast_mul,←Int.cast_pow,Zsqrtd.im_intCast]
    exact (by change offset (value A (unpack (w j)))=0; rw [hz]; exact zero ..)
  · intro i j h
    apply absinj
    change |offset (value A (unpack (w i)))|=|offset (value A (unpack (w j)))|
    rw [h]
  · obtain ⟨P,Q,R⟩ := physical_row_shapes he hp hq hr prim sq ha hb hc matchD
    intro l i j hi hj
    have I := (keeps_star (binaryMatrix M i) l).mp hi
    have J := (keeps_star (binaryMatrix M j) l).mp hj
    fin_cases l
    · change (if M.P i=2 then (1:Digit) else 0)=1 at I
      change (if M.P j=2 then (1:Digit) else 0)=1 at J
      exact P i j (fun h => by simp [h] at I) (fun h => by simp [h] at J)
    · exact Q i j I J
    · exact R i j I J
  · obtain ⟨j,i,S⟩ := has_star he hp hq hr prim distinct sq ha hb hc B matchD binary
    exact ⟨j,i,(keeps_star _ _).mpr S⟩
  · intro o
    by_cases h : o.val<2
    · exact no_coherent_corner B h S nz absinj
    · exact no_coherent_edge B (by omega) S nz

#print axioms physical_split
end ThreePrimeResidual.Physical.Binary
