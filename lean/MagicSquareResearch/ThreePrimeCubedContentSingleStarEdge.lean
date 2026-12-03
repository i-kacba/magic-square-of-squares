import MagicSquareResearch.ThreePrimeCubedContentSingleStarDeterminant

/-! A depth-two marker on the first axial pair gives a pure comparison
of the retained corners, independent of the entirely extreme row. -/
namespace ThreePrimeResidual.CubedContent.SingleStar
open MagicSquareCenter StageTwo Physical FullPrime ContentCensus
open Physical.Binary.ThreeBlock

def edgeCode : ProfileCode := (20,2,201)

local macro "unpack_edge_word" : tactic =>
  `(tactic| (norm_num [edgeCode,ProfileCode.indices,words,fullWord,block,generators,
     exponents,profile,star_mul,star_pow,Matrix.cons_val_two,Matrix.cons_val_three,
     Matrix.vecHead,Matrix.vecTail] <;> ring))

theorem excluded_edge (D : PrimeWords) (L : HasLayout D edgeCode.indices) : False := by
  let I := edgeCode.indices
  obtain ⟨σ,H⟩ := Coupled.signed_layout L
  have aP := primitive_gaussian_power D.hp D.po D.na 2
  have aN : normZ (D.a^2)=(D.p:ℤ)^2 := by rw [normZ_pow,D.na]
  have aO : Odd (normZ (D.a^2)) := by rw [aN]; exact (odd_prime D.po).pow
  obtain ⟨P⟩ := EFERunge.component_at_divisor aP aO (s:=D.p^2)
    (by simpa only [aN,Nat.cast_pow] using (dvd_refl ((D.p:ℤ)^2)))
  let f := P.f
  let B := (star D.a)^6*(star D.b)^2
  let V := (star D.c)^2
  have aUnit : IsUnit (f (star D.a)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (f (star D.a)*f (star D.a)) by
      simpa only [f,star_pow,star_mul,map_pow,map_mul,pow_two] using P.other)
  have bUnit : IsUnit (f (star D.b)) :=
    (EFERunge.units_at_coprime_norm f (s:=D.p^2) (c:=D.b) (by
      rw [D.nb,Int.natAbs_natCast]
      exact ((Nat.coprime_primes D.hp D.hq).mpr D.pq).pow_left 2)).2
  have U : IsUnit (f B) := by simpa [B] using (aUnit.pow 6).mul (bUnit.pow 2)
  have kill : f D.a^4=0 := by simpa only [f,map_pow,←pow_mul] using P.kill
  have kill12 : f D.a^12=0 := by
    rw [show (12:ℕ)=4*3 by decide,pow_mul,kill,zero_pow (by decide : (3:ℕ)≠0)]
  have Z : f (star B)^2=0 := by
    simp only [B,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul]
    rw [show (6*2:ℕ)=12 by decide,kill12,mul_zero]
  have pin : D.a*star D.a=(D.p:G) := by
    rw [←Int.cast_natCast,←D.na,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have M : ((D.p^2:ℕ):G) ∣ words D I 2 := by
    refine ⟨(star D.a)^2*(star D.b)^2*(star D.c)^2,?_⟩
    change words D edgeCode.indices 2 = _
    rw [Nat.cast_pow,←pin]
    unpack_edge_word
  have marker : (↑((D.p^2)^2):ℤ) ∣ offset (words D I 2) := by
    simpa only [Nat.cast_pow] using rational_square_divides_offset M
  have W₀ : words D I 0 = B*V := by
    change words D edgeCode.indices 0 = (star D.a)^6*(star D.b)^2*(star D.c)^2
    unpack_edge_word
  have W₁ : words D I 1 = B*star V := by
    change words D edgeCode.indices 1 = (star D.a)^6*(star D.b)^2*star ((star D.c)^2)
    unpack_edge_word
  have E : PM (offset (words D I 0):ZMod ((D.p^2)^2)) (offset (words D I 1):ZMod ((D.p^2)^2)) := by
    simpa [show Coupled.weight (2:Fin 4) 0=1 by decide,
      show Coupled.weight (2:Fin 4) 1=1 by decide,conjugate] using
      Coupled.pair_projection (m:=2) (i:=0) (j:=1) H marker false false
  rw [W₀,W₁] at E
  have cmp : PM (f (V^2)) (f (star (V^2))) := by
    rcases E with h|h
    · left
      simpa only [Int.cast_one,one_mul,star_pow,map_pow] using
        SharedCornerBalanced.projection_reduce f U Z (Z:=V) (W:=star V) (c:=1) (d:=1)
          (by simpa using h)
    · right
      simpa only [Int.cast_one,Int.cast_neg,one_mul,neg_one_mul,star_pow,map_pow] using
        SharedCornerBalanced.projection_reduce f U Z (Z:=V) (W:=star V) (c:=1) (d:= -1)
          (by simpa using h)
  let c := star D.c
  have cN : normZ c=(D.r:ℤ) := (normZ_star _).trans D.nc
  have cp : EFEComposite.Primitive c := by simpa using primitive_gaussian_power D.hr D.ro cN 1
  have co : Odd (normZ c) := by rw [cN]; exact odd_prime D.ro
  have cg : 1<normZ c := by rw [cN]; exact_mod_cast D.hr.one_lt
  have E₄ := EFEComposite.pow_off_axes cp co cg (by decide : (0:ℕ)<4)
  have axs : (V^2).re≠0 ∧ (V^2).im≠0 := by simpa only [V,c,←pow_mul] using E₄
  have p8 : (D.p:ℤ)^8≤(D.r:ℤ)^4 := by
    have N : normZ (V^2)=(D.r:ℤ)^4 := by simp [V,normZ_star,normZ_pow,D.nc,←pow_mul]
    have height {a : ℤ} (d : (↑((D.p^2)^2):ℤ)∣a) (a0 : a≠0) : (D.p:ℤ)^8≤a^2 := by
      have e := Int.le_of_dvd (abs_pos.mpr a0)
        (show (↑((D.p^2)^2):ℤ)∣|a| by rwa [dvd_abs])
      simp only [Nat.cast_pow,←pow_mul] at e
      nlinarith only [pow_le_pow_left₀ (show (0:ℤ)≤(D.p:ℤ)^4 by positivity) e 2,sq_abs a]
    change (V^2).re^2+(V^2).im^2=(D.r:ℤ)^4 at N
    rcases coordinates_four D.hp D.po f cmp with d|d
    · linarith only [N,height d axs.1,sq_nonneg (V^2).im]
    · linarith only [N,height d axs.2,sq_nonneg (V^2).re]
  have R := (show Coupled.PairSpec from ⟨true,3,0,2,2,0⟩).height D
    (I:=edgeCode.indices) (by decide) H (by decide)
  change 6*(D.r:ℤ)^2 < ((D.p:ℤ)^2*(D.q:ℤ)^0)^2 at R
  rw [pow_zero,mul_one] at R
  have R2 := pow_lt_pow_left₀ R (by positivity) (by decide : (2:ℕ)≠0)
  nlinarith only [R2,p8,sq_nonneg ((D.r:ℤ)^2)]

theorem square_excluded_edge (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D edgeCode.indices) (g 0 0-g 1 1) (g 0 2-g 1 1)) : False :=
  excluded_of_lines (fun L _ => excluded_edge D L) lines distinct fit

#print axioms square_excluded_edge
end ThreePrimeResidual.CubedContent.SingleStar
