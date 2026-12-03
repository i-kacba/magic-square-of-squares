import MagicSquareResearch.ThreePrimeStageFiveComparison
import MagicSquareResearch.ThreePrimeStageTwoInputs

/-! A coupled axis comparison retains the square of the whole divisor prime
in one coordinate factor of the half power. -/
namespace ThreePrimeResidual.StageSix
open FullPrime StageFive StageTwo Physical Physical.Binary AuditStageOne

theorem sharp_axis {W : Fin 4 → G} {a b c : ℕ} {A β C : G}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ba : b≠a) (bc : b≠c)
    (bo : b%2=1) (co : c%2=1) (na : normZ A=a) (nb : normZ β=b) (nc : normZ C=c)
    (L : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (o : Fin 4) (flip : Fin 3 → Bool) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (u v w n : ℕ) (hn : 0<n)
    (hi : (oriented W o flip i)^2=common A β C u v w true*(C^n)^2)
    (hj : (oriented W o flip j)^2=common A β C u v w true*star ((C^n)^2))
    (hx : β*star β∣oriented W o flip k) (ci : coefficient o i=1) (cj : coefficient o j=1) :
    (b:ℤ)^4 < 2*(c:ℤ)^n := by
  let F := common A β C u v w true
  have nβ : normZ (star β)=b := (normZ_star _).trans nb
  have bp : EFEComposite.Primitive β := by simpa using primitive_gaussian_power hb bo nb 1
  have odd : Odd (b:ℤ) := by exact_mod_cast Nat.odd_iff.mpr bo
  have comp {D : G} {d : ℕ} (dd : d.Prime) (ne : b≠d) (N : normZ D=d) : IsCoprime (star β) D := by
    apply cop_gauss; rw [nβ,N]; simpa using (Nat.coprime_primes hb dd).mpr ne
  have bb := (cop_conj bp (nb ▸ odd)).symm
  have cf : IsCoprime ((star β)^2) F := by
    exact (((comp ha ba na).pow_right (n:=u)).mul_right (bb.pow_right (n:=v+2)) |>.mul_right
      ((comp hc bc nc).pow_right (n:=w))).pow_left
  have df : β^2∣F := by
    refine ⟨A^u*β^v*C^w,?_⟩; simp [F,common,StageTwo.side,pow_add]; ring
  obtain ⟨x,y,k,h⟩ := divide_pair L o flip i j k ij ik jk hi hj hx df cf false ci cj
  obtain ⟨P⟩ := component hb bo nβ
  have zero := congrArg P.f h
  simp only [map_add,map_mul,map_pow,map_intCast,P.kill,zero_mul] at zero
  have pm : PM (P.f ((C^n)^2)) (P.f (star ((C^n)^2))) := by
    simp only [star_pow,map_pow]
    cases x <;> cases y <;> norm_num [signI] at zero <;>
      first | (left; linear_combination zero) | (left; linear_combination -zero) |
              (right; linear_combination zero) | (right; linear_combination -zero)
  have axes := EFEComposite.pow_off_axes (by simpa using primitive_gaussian_power hc co nc 1)
    (show Odd (normZ C) by rw [nc]; exact_mod_cast Nat.odd_iff.mpr co)
    (show 1<normZ C by rw [nc]; exact_mod_cast hc.one_lt) (Nat.mul_pos hn (by decide : 0<2))
  have free : ¬ (b:ℤ) ∣ normZ (C^n) := by
    rw [normZ_pow,nc]; intro dv
    have h : b∣c^n := by exact_mod_cast dv
    exact bc ((Nat.dvd_prime hc).mp (hb.dvd_of_dvd_pow h) |>.resolve_left hb.ne_one)
  have H := edge_height hb bo free (by simpa only [pow_mul] using axes) (diff_coords hb bo P.f pm)
  rw [normZ_pow,nc] at H
  obtain ⟨l,E⟩ := odd.pow (n:=4)
  omega

theorem incompatible {p r : ℤ} (P : 5≤p) (R : 0<r)
    (a : p^4<2*r^2) (b : r^4≤2*p^4) : False := by
  have aa := pow_lt_pow_left₀ a (by positivity) (by decide : (2:ℕ)≠0)
  have h : p^4 < 8 := by
    apply lt_of_mul_lt_mul_left (a:=p^4) _ (by positivity)
    nlinarith only [aa,b]
  nlinarith only [h,pow_le_pow_left₀ (by decide : (0:ℤ)≤5) P 4]

#print axioms sharp_axis
end ThreePrimeResidual.StageSix
