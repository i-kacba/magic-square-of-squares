import MagicSquareResearch.ThreePrimeSharedEdgeJointExact

/-! Common signed projections at all three prime squares. -/
namespace ThreePrimeResidual.SharedEdge.JointInterior
open MagicSquareCenter
open ThreePrimeResidual.SharedEdge.Balanced (Sign component_power pm_of_coeff pm_symm)
open SharedCornerBalanced (side projection_reduce joint_square_dvd)

def word (P Q R : G) (b c : Fin 3 → Bool) (i : Fin 3) : G :=
  (side P (b i))^4*(side Q (c i))^4*R^2

def reducedBlocks (P Q : G) (b c : Fin 3 → Bool) (i : Fin 3) : G :=
  (side P (b i))^8*(side Q (c i))^8

theorem word_offset (P Q R : G) (b c : Fin 3 → Bool) (i : Fin 3) :
    offset (word P Q R b c i)=(reducedBlocks P Q b c i*R^4).im := by
  simp only [offset,word,reducedBlocks,mul_pow,←pow_mul,Nat.reduceMul]

abbrev Equation {n : ℕ} (f : G →+* ZMod n) (Q : G) (e : Fin 3 → ℤ) (i j : Fin 3) : Prop :=
  (coefficient j:ZMod n)*f (Q^8)=
    ((e i*e j:ℤ):ZMod n)*(coefficient i:ZMod n)*f (star (Q^8))

def comparisonWord (Q : G) (e : Fin 3 → ℤ) (i j : Fin 3) : G :=
  (coefficient j:G)*Q^8-((e i*e j*coefficient i:ℤ):G)*star (Q^8)

private theorem pair_at_r {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    {P Q R : G} (NP : normZ P=p) (C : Component r (star R))
    {b c : Fin 3 → Bool} {i j : Fin 3} (pair : Pair b c i j)
    {e : Fin 3 → ℤ} (S : ∀ i, Sign (e i)) {x : ℤ}
    (signed : ∀ i, (offset (word P Q R b c i):ZMod (r^2))=
      (e i:ZMod (r^2))*(coefficient i:ZMod (r^2))*(x:ZMod (r^2))) :
    Equation C.f Q e i j := by
  have E : (coefficient j:ZMod (r^2))*(offset (word P Q R b c i):ZMod (r^2))=
      ((e i*e j*coefficient i:ℤ):ZMod (r^2))*(offset (word P Q R b c j):ZMod (r^2)) := by
    rw [signed i,signed j]
    rcases S j with h|h <;> rw [h] <;> push_cast <;> ring
  obtain ⟨eq,h,k⟩ := pair
  let T := (side P (b i))^4
  let A := R^2*T
  have N : normZ (side P (b i))=p := (SharedCornerBalanced.norm_side ..).trans NP
  obtain ⟨U,K⟩ := component_power C 2 (by decide)
  have UA : IsUnit (C.f A) := by
    simpa only [A,T,map_mul,map_pow] using U.mul ((norm_units hr hp pr.symm N C.f).1.pow 4)
  have KA : C.f (star A)^2=0 := by
    rw [show A=R^2*T from rfl,star_mul,map_mul,mul_pow,K,mul_zero]
  have V₀ : word P Q R b c i=A*Q^4 := by
    unfold word
    rw [show side Q (c i)=Q by simp [h,side]]
    dsimp [A,T]
    ring
  have V₁ : word P Q R b c j=A*(star Q)^4 := by
    unfold word
    rw [←eq,show side Q (c j)=star Q by simp [k,side]]
    dsimp [A,T]
    ring
  rw [V₀,V₁] at E
  have H := projection_reduce C.f UA KA E
  simpa only [Equation,Int.cast_mul,←map_pow,←pow_mul,Nat.reduceMul,star_pow,mul_assoc] using H

private theorem eq_norm {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    {Q : G} {e : Fin 3 → ℤ} {i j : Fin 3}
    {f : G →+* ZMod (p^2)} {g : G →+* ZMod (r^2)}
    (E : Equation f Q e i j) (F : Equation g Q e i j) :
    (↑((p*r)^2):ℤ) ∣ normZ (comparisonWord Q e i j) := by
  have zero {n : ℕ} (l : G →+* ZMod n) (H : Equation l Q e i j) :
      l (comparisonWord Q e i j)=0 := by
    simp only [comparisonWord,map_sub,map_mul,map_intCast,Int.cast_mul,mul_assoc]
    simp only [Equation,Int.cast_mul,mul_assoc] at H
    rw [H,sub_self]
  exact joint_square_dvd hp hr pr (EFEExceptional.norm_div f (zero f E))
    (EFEExceptional.norm_div g (zero g F))

/-- Each pair uses one sign product at the squared depth-two and simple
primes, and both simple-prime equations use the same component. -/
theorem simultaneous {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {b c : Fin 3 → Bool} {e : Fin 3 → ℤ} (S : ∀ i, Sign (e i)) {x : ℤ}
    (atP : ∀ i, (offset (word P Q R b c i):ZMod (p^2))=
      (e i:ZMod (p^2))*(coefficient i:ZMod (p^2))*(x:ZMod (p^2)))
    (atQ : ∀ i, (offset (word P Q R b c i):ZMod (q^2))=
      (e i:ZMod (q^2))*(coefficient i:ZMod (q^2))*(x:ZMod (q^2)))
    (atR : ∀ i, (offset (word P Q R b c i):ZMod (r^2))=
      (e i:ZMod (r^2))*(coefficient i:ZMod (r^2))*(x:ZMod (r^2))) :
    ∃ f : G →+* ZMod (r^2),
      (∀ i j, Pair b c i j → ∃ g : G →+* ZMod (p^2),
        Equation g Q e i j ∧ Equation f Q e i j ∧
        (↑((p*r)^2):ℤ)∣normZ (comparisonWord Q e i j)) ∧
      (∀ i j, Pair c b i j → ∃ g : G →+* ZMod (q^2),
        Equation g P e i j ∧ Equation f P e i j ∧
        (↑((q*r)^2):ℤ)∣normZ (comparisonWord P e i j)) := by
  obtain ⟨C⟩ := component hr ro ((normZ_star R).trans NR)
  have swap (i : Fin 3) : word Q P R c b i=word P Q R b c i := by
    unfold word
    rw [mul_comm ((side Q (c i))^4)]
  refine ⟨C.f,?_,?_⟩
  · intro i j U
    obtain ⟨g,G'⟩ := same_side_equation hp hr pr po NP NR U S atP
    have H := pair_at_r hp hr pr NP C U S atR
    exact ⟨g,G',H,eq_norm hp hr pr G' H⟩
  · intro i j U
    have T (i : Fin 3) : (offset (word Q P R c b i):ZMod (q^2))=
        (e i:ZMod (q^2))*(coefficient i:ZMod (q^2))*(x:ZMod (q^2)) := by rw [swap,atQ]
    have K (i : Fin 3) : (offset (word Q P R c b i):ZMod (r^2))=
        (e i:ZMod (r^2))*(coefficient i:ZMod (r^2))*(x:ZMod (r^2)) := by rw [swap,atR]
    obtain ⟨g,G'⟩ := same_side_equation hq hr qr qo NQ NR U S T
    have H := pair_at_r hq hr qr NQ C U S K
    exact ⟨g,G',H,eq_norm hq hr qr G' H⟩

private theorem pure_coordinate {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (ro : r%2=1) {Q : G} {e : Fin 3 → ℤ} {i j : Fin 3}
    (hi : i≠2) (hj : j≠2) (S : Sign (e i*e j))
    {f : G →+* ZMod (p^2)} {g : G →+* ZMod (r^2)}
    (E : Equation f Q e i j) (F : Equation g Q e i j) :
    (↑((p*r)^2):ℤ)∣(Q^8).re ∨ (↑((p*r)^2):ℤ)∣(Q^8).im := by
  rcases S with h|h
  · right
    apply joint_square_dvd hp hr pr
    · exact EFEExceptional.imag_dvd_of_eq hp po f (by simpa [Equation,coefficient,hi,hj,h] using E)
    · exact EFEExceptional.imag_dvd_of_eq hr ro g (by simpa [Equation,coefficient,hi,hj,h] using F)
  · left
    apply joint_square_dvd hp hr pr
    · exact EFEExceptional.real_dvd_of_neg hp po f (by simpa [Equation,coefficient,hi,hj,h] using E)
    · exact EFEExceptional.real_dvd_of_neg hr ro g (by simpa [Equation,coefficient,hi,hj,h] using F)

/-- An equal-coefficient pair bounds the product of its two moduli
by the square of the remaining prime. -/
theorem pure_product_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {Q : G} (NQ : normZ Q=q) {e : Fin 3 → ℤ} {i j : Fin 3}
    (hi : i≠2) (hj : j≠2) (S : Sign (e i*e j))
    {f : G →+* ZMod (p^2)} {g : G →+* ZMod (r^2)}
    (E : Equation f Q e i j) (F : Equation g Q e i j) :
    p*r≤q^2 := by
  apply corner_height (a:=Q^2) (q:=p*r)
  · simpa only [normZ_pow,NQ,Nat.cast_pow]
  · simpa only [←pow_mul,Nat.reduceMul] using
      SharedCornerBalanced.prime_axes hq qo NQ (by decide : 0<8)
  · simpa only [←pow_mul,Nat.reduceMul] using pure_coordinate hp hr pr po ro hi hj S E F

theorem skew_comparison {n : ℕ} {f : G →+* ZMod n} {Q : G} {e : Fin 3 → ℤ} {i j : Fin 3}
    (ne : i≠j) (w : i=2 ∨ j=2) (S : Sign (e i*e j))
    (E : Equation f Q e i j) : Skew f Q := by
  rcases w with rfl|rfl
  · have H : PM (f (Q^8)) (2*f (star (Q^8))) := pm_of_coeff S
      (by simpa [Equation,coefficient,ne.symm,mul_assoc] using E)
    exact Or.inl H
  · have H : PM (2*f (Q^8)) (f (star (Q^8))) := pm_of_coeff S
      (by simpa [Equation,coefficient,ne] using E)
    exact Or.inr (pm_symm H)

#print axioms simultaneous
#print axioms pure_product_bound
#print axioms skew_comparison
end ThreePrimeResidual.SharedEdge.JointInterior

