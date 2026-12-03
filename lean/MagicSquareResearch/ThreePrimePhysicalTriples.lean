import MagicSquareResearch.ThreePrimePhysicalRows
import MagicSquareResearch.ThreePrimePhysicalContent

/-! The intermediate row forces both signs in some lower row after every deletion. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter FullPrime

/-- Each row gives the ordered retained triple after deleting its index. -/
def retained : Fin 4 → Fin 3 → Fin 4 :=
  ![![1,2,3],![0,2,3],![0,1,3],![0,1,2]]

private theorem away : ∀ o i, retained o i ≠ o := by decide
private theorem separate : ∀ o, retained o 1 ≠ retained o 2 := by decide

private def flipY (o : Fin 4) := decide (o.val < 3)
private def flipZ (o : Fin 4) := decide (o.val ≠ 0)

private theorem local_relation (o : Fin 4) (x y : ℤ) :
    let D := fun j => directions x y (retained o j)
    (if decide (o.val<2) then D 0+D 0 else D 0) +
      signed (flipY o) (D 1) + signed (flipZ o) (D 2) = 0 := by
  fin_cases o <;> simp [directions,retained,flipY,flipZ,signed] <;> ring

private theorem abs_sign (s : Bool) (z : G) : |(signed s z).im|=|z.im| := by
  cases s <;> simp [signed,Zsqrtd.im_neg]
private theorem signNorm (s : Bool) (z : G) : normZ (signed s z)=normZ z := by
  cases s <;> simp [signed,normZ,Zsqrtd.re_neg,Zsqrtd.im_neg]
private theorem signIm (s : Bool) (z : G) : (signed s z).im=signed s z.im := by
  cases s <;> simp [signed,Zsqrtd.im_neg]
private theorem signOdd (s : Bool) {z : G} (h : Odd z.re) : Odd (signed s z).re := by
  cases s <;> simp [signed,Zsqrtd.re_neg,h]
private theorem signDiv (s : Bool) {u z : G} (h : u∣z) : u∣signed s z := by
  cases s <;> simp [signed,h]

/-- Every mixed-free ternary triple has a single side dividing all three
words in this block, including its possible balanced incidence. -/
private theorem nonmixed : ∀ (f : Fin 4 → Fin 3) (o : Fin 4), Audit.mixed (code f) o = false →
    (∀ i : Fin 3, (f (retained o i)).val ≤ 1) ∨ (∀ i : Fin 3, 1 ≤ (f (retained o i)).val) := by
  intro f
  let v : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 4 → Fin 3) := fun a b c d => ![a,b,c,d]
  have finite : ∀ a b c d : Fin 3, ∀ o : Fin 4, Audit.mixed (code (v a b c d)) o = false →
      (∀ i : Fin 3, ((v a b c d) (retained o i)).val ≤ 1) ∨ (∀ i : Fin 3, 1 ≤ ((v a b c d) (retained o i)).val) := by
    decide +kernel
  have E : f=v (f 0) (f 1) (f 2) (f 3) := by funext i; fin_cases i <;> rfl
  simpa only [←E] using finite (f 0) (f 1) (f 2) (f 3)

private theorem side {q : ℕ} {b : G} (hb : normZ b=q) (f : Fin 4 → Fin 3) (o : Fin 4)
    (h : Audit.mixed (code f) o=false) :
    ∃ B : G, normZ B=q ∧ ∀ i, B ∣ block b 2 (f (retained o i)) := by
  rcases nonmixed f o h with low|high
  · refine ⟨star b,(normZ_star _).trans hb,fun i => dvd_mul_of_dvd_right (dvd_pow_self _ ?_) _⟩
    have := low i
    omega
  · refine ⟨b,hb,fun i => dvd_mul_of_dvd_left (dvd_pow_self _ ?_) _⟩
    have := high i
    omega

/-- Frustration follows for any deletion whose three oriented p-indices
are nonzero, including a retained intermediate index. -/
theorem physical_frustration {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (ha : normZ a=p) (hb : normZ b=q) (hc : normZ c=r)
    {M : Rows} {x y : ℤ} (aligned : Matches M a b c x y)
    (inj : Function.Injective fun j => |directions x y j|) (o : Fin 4)
    (active : ∀ i, (M.P (retained o i)).val≤1) :
    Audit.mixed (code M.Q) o=true ∨ Audit.mixed (code M.R) o=true := by
  by_contra! h
  obtain ⟨B,hB,Bd⟩ := side hb M.Q o (by simpa using h.1)
  obtain ⟨C,hC,Cd⟩ := side hc M.R o (by simpa using h.2)
  let W := fun i => M.col a b c (retained o i)
  let E : ℤ := ((p:ℤ)^2*q*r)^2
  have Epos : 0<E := by dsimp [E]; exact_mod_cast pow_pos (mul_pos (mul_pos (pow_pos hp.pos 2) hq.pos) hr.pos) 2
  have N (i) : normZ (W i)=E := by
    dsimp only [W,Rows.col,word]
    rw [normZ_mul,normZ_mul,block_norm _ (by have := (M.P (retained o i)).isLt; omega),
      block_norm _ (by have := (M.Q (retained o i)).isLt; omega),
      block_norm _ (by have := (M.R (retained o i)).isLt; omega),ha,hb,hc]
    dsimp [E]; ring
  have oddE : Odd E := by
    have O {s : ℕ} (h : s%2=1) : Odd (s:ℤ) := by exact_mod_cast Nat.odd_iff.mpr h
    exact (((O po).pow.mul (O qo)).mul (O ro)).pow
  have oddX (i) : Odd ((W i)^2).re := by
    obtain ⟨t,ht⟩ := oddE
    refine ⟨t-(W i).im^2,?_⟩
    have e := (N i).trans ht
    change (W i).re^2+(W i).im^2=_ at e
    simp [sq,Zsqrtd.re_mul]
    linarith only [e]
  have castSign (i : Fin 3) : ∃ t : Bool, (signed t ((W i)^2)).im = directions x y (retained o i) := by
    rcases abs_eq_abs.mp (aligned (retained o i)) with u|u
    · exact ⟨false,u.symm⟩
    · exact ⟨true,by simpa [signed,offset,W] using u.symm⟩
  choose t D using castSign
  let Z := fun i => signed (t i) ((W i)^2)
  let X := Z 0
  let Y := signed (flipY o) (Z 1)
  let T := signed (flipZ o) (Z 2)
  let twice := decide (o.val<2)
  let H := sum3 twice X Y T
  have real : H.im=0 := by
    have ZD (i : Fin 3) : (Z i).im=directions x y (retained o i) := D i
    have hIm : H.im=(if twice then X.im+X.im else X.im)+Y.im+T.im := by
      dsimp only [H,sum3]
      cases twice <;> simp [Zsqrtd.im_add]
    rw [hIm]
    simpa only [X,Y,T,signIm,ZD,twice] using local_relation o x y
  have sep : |Y.im|≠|T.im| := by
    dsimp [Y,T,Z]
    rw [abs_sign,abs_sign,abs_sign,abs_sign]
    intro eq
    exact separate o (inj ((aligned _).trans (eq.trans (aligned _).symm)))
  have sn i : normZ (Z i)=E^2 := by dsimp only [Z]; rw [signNorm,normZ_pow,N]
  have so i : Odd (Z i).re := signOdd _ (oddX _)
  have size := sum_bounds Epos (sn 0) ((signNorm _ _).trans (sn 1)) ((signNorm _ _).trans (sn 2))
    (so 0) (signOdd _ (so 1)) (signOdd _ (so 2)) sep twice real
  have all {D : G} {n : ℕ} (hd : ∀ i, D^n ∣ W i) : D^(n*2) ∣ H := by
    have d i : D^(n*2) ∣ Z i := by
      rw [pow_mul]
      exact signDiv _ (pow_dvd_pow_of_dvd (hd i) 2)
    dsimp only [H,sum3]
    apply dvd_add _ (signDiv _ (d 2))
    apply dvd_add _ (signDiv _ (d 1))
    split
    · exact dvd_add (d 0) (d 0)
    · exact d 0
  apply content_contradiction hp hq hr pq pr qr po qo ro ((normZ_star _).trans ha) hB hC
    (all (D:=star a) (n:=3) ?_) (all (D:=B) (n:=1) ?_) (all (D:=C) (n:=1) ?_) real size.1 size.2
  · intro i
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow _ (by have := active i; omega)
  · intro i
    rw [pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Bd i) _) _
  · intro i
    rw [pow_one]
    exact dvd_mul_of_dvd_right (Cd i) _

#print axioms physical_frustration
end ThreePrimeResidual.Physical
