import MagicSquareResearch.ThreePrimeCubedContentSingleStarRemaining
import MagicSquareResearch.EFEPhaseTorus
import MagicSquareResearch.EFERungeCompositeComponent

/-! The two errors on the signed, stripped board lie on the same integral
Gaussian line. The primitive direction is the fourth power over the free
prime. This retains information which is lost on taking the determinant. -/
namespace ThreePrimeResidual.CubedContent.SingleStar
open MagicSquareCenter StageTwo Physical FullPrime ContentCensus
open Physical.Binary (signI)
open Physical.Binary.ThreeBlock
open Physical.Binary.FourPrime.AllUnit (signedG)
open MagicSquareCenter.Witness.ResidualFourBlock (errors)

def FreeRow (I : Indices) (b : Bool) : Prop :=
  ∀ j, I j (Coupled.activeRow b)=0 ∨ I j (Coupled.activeRow b)=2

instance (I : Indices) (b : Bool) : Decidable (FreeRow I b) := by
  unfold FreeRow
  infer_instance

def freeGen (D : PrimeWords) (b : Bool) : G := if b then D.c else D.b
def retainedGen (D : PrimeWords) (b : Bool) : G := if b then D.b else D.c

def aligned (I : Indices) (b : Bool) : Indices :=
  flipColumns I (fun j => decide (I j (Coupled.activeRow b)=0))

/-- The two remaining blocks after orienting the free row to index two. -/
def stripFree (D : PrimeWords) (I : Indices) (b : Bool) (j : Fin 4) : G :=
  (block D.a 6 (aligned I b j 0) *
    block (retainedGen D b) 2 (aligned I b j (Coupled.otherRow b)))^2

def signedFree (D : PrimeWords) (I : Indices) (b : Bool) (σ : Fin 4 → Bool) : Fin 4 → G :=
  fun j => signedG (σ j) (stripFree D I b j)

private theorem free_index {I : Indices} {b : Bool} (free : FreeRow I b) (j : Fin 4) :
    aligned I b j (Coupled.activeRow b)=2 := by
  rcases free j with h|h <;> cases b <;>
    simp [Coupled.activeRow] at h <;>
    simp [aligned,flipColumns,Coupled.activeRow,h,exponents]

theorem strip_projection {D : PrimeWords} {I : Indices} {b : Bool} (range : InRange I)
    (free : FreeRow I b) (j : Fin 4) :
    |((freeGen D b)^4*stripFree D I b j).im|=|offset (words D I j)| := by
  let J := aligned I b
  have E : (freeGen D b)^4*stripFree D I b j = (words D J j)^2 := by
    have H := free_index free j
    cases b
    · change J j 1=2 at H
      change D.b^4*(block D.a 6 (J j 0)*block D.c 2 (J j 2))^2 =
        (block D.a 6 (J j 0)*block D.b 2 (J j 1)*block D.c 2 (J j 2))^2
      rw [H]
      simp only [block,Nat.sub_self,pow_zero,mul_one,mul_pow,←pow_mul]
      ring
    · change J j 2=2 at H
      change D.c^4*(block D.a 6 (J j 0)*block D.b 2 (J j 1))^2 =
        (block D.a 6 (J j 0)*block D.b 2 (J j 1)*block D.c 2 (J j 2))^2
      rw [H]
      simp only [block,Nat.sub_self,pow_zero,mul_one,mul_pow,←pow_mul]
      ring
  rw [E]
  change |offset (words D J j)|=_
  rw [show J=flipColumns I (fun j => decide (I j (Coupled.activeRow b)=0)) from rfl,
    flipColumns_word D range]
  cases decide (I j (Coupled.activeRow b)=0) <;>
    simp [conjugate,offset,←star_pow,Zsqrtd.im_star]

private theorem signed_projection {W V : Fin 4 → G} {C : G}
    (L : Layout (offset (W 0)) (offset (W 1)) (offset (W 2)) (offset (W 3)))
    (project : ∀ j, |(C*V j).im|=|offset (W j)|) :
    ∃ (x y : ℤ) (σ : Fin 4 → Bool), ∀ j,
      (C*signedG (σ j) (V j)).im=directions x y j := by
  obtain ⟨σ,H⟩ := Coupled.signed_layout L
  let d := Coupled.signedOffsets W σ
  have axes (j : Fin 4) : d j=directions (d 0) (d 1) j := by
    fin_cases j
    · rfl
    · rfl
    · exact H.1
    · exact H.2
  have pick (j : Fin 4) : ∃ t : Bool,
      (C*signedG t (V j)).im=directions (d 0) (d 1) j := by
    rw [←axes j]
    have P : |(C*V j).im|=|d j| := by
      cases S : σ j <;> simpa [d,Coupled.signedOffsets,signI,S] using project j
    rcases abs_eq_abs.mp P with E|E
    · exact ⟨true,by simpa [signedG] using E⟩
    · exact ⟨false,by simp [signedG,mul_neg,Zsqrtd.im_neg,E]⟩
  choose t ht using pick
  exact ⟨d 0,d 1,t,ht⟩

theorem primitive_line_iff {C E : G} (P : EFEComposite.Primitive C) (C0 : C≠0) :
    (C*E).im=0 ↔ ∃ k : ℤ, E=(k:G)*star C := by
  constructor
  · intro h
    let x := (C*E).re
    have X : (x:G)=C*E := by ext <;> simp [x,h]
    obtain ⟨k,K⟩ := primitive_norm_dvd_integer P (show C∣(x:G) from ⟨E,X⟩)
    refine ⟨k,mul_left_cancel₀ C0 ?_⟩
    calc
      C*E = (x:G) := X.symm
      _ = ((normZ C*k:ℤ):G) := congrArg (Int.castRingHom G) K
      _ = C*((k:G)*star C) := by rw [Int.cast_mul,normZ_eq,Zsqrtd.norm_eq_mul_conj]; ring
  · rintro ⟨k,rfl⟩
    rw [show C*((k:G)*star C)=((k*normZ C:ℤ):G) by
      rw [Int.cast_mul,normZ_eq,Zsqrtd.norm_eq_mul_conj]; ring]
    simp

def FitsFreeLine (D : PrimeWords) (I : Indices) (b : Bool) (σ : Fin 4 → Bool) : Prop :=
  ∃ n k : ℤ, let E := errors (signedFree D I b σ)
    E.1=(n:G)*star ((freeGen D b)^4) ∧ E.2=(k:G)*star ((freeGen D b)^4)

private theorem free_prime_data (D : PrimeWords) (b : Bool) :
    (Coupled.activePrime D b).Prime ∧ Coupled.activePrime D b % 2=1 ∧
      normZ (freeGen D b) = Coupled.activePrime D b := by
  cases b
  · exact ⟨D.hq,D.qo,D.nb⟩
  · exact ⟨D.hr,D.ro,D.nc⟩

/-- Both integral layout equations force the very same signed errors to
be rational-integer multiples of a single primitive Gaussian fourth power. -/
theorem free_line_of_layout (D : PrimeWords) {I : Indices} (range : InRange I) (b : Bool)
    (free : FreeRow I b) (L : HasLayout D I) :
    ∃ σ, FitsFreeLine D I b σ := by
  obtain ⟨hp,odd,N⟩ := free_prime_data D b
  let C := (freeGen D b)^4
  have cp : EFEComposite.Primitive C := primitive_gaussian_power hp odd N 4
  have C0 : C≠0 := pow_ne_zero _ (EFEPhaseFibers.generator_ne hp N)
  obtain ⟨x,y,σ,P⟩ := signed_projection L (strip_projection (D:=D) range free)
  let E := errors (signedFree D I b σ)
  have PE (j : Fin 4) : (C*signedFree D I b σ j).im=directions x y j := P j
  have E₀ : (C*E.1).im=0 := by
    simp only [E,errors,mul_sub,Zsqrtd.im_sub,PE]
    change x+y-x-y=0
    ring
  have E₁ : (C*E.2).im=0 := by
    simp only [E,errors,mul_sub,mul_add,Zsqrtd.im_add,Zsqrtd.im_sub,PE]
    change x-y-x+y=0
    ring
  obtain ⟨n,A⟩ := (primitive_line_iff cp C0).mp E₀
  obtain ⟨k,B⟩ := (primitive_line_iff cp C0).mp E₁
  exact ⟨σ,n,k,A,B⟩

theorem cross_of_free_line {D : PrimeWords} {I : Indices} {b : Bool} {σ : Fin 4 → Bool}
    (L : FitsFreeLine D I b σ) : cross (signedFree D I b σ)=0 := by
  obtain ⟨n,k,A,B⟩ := L
  unfold cross
  rw [A,B]
  simp only [star_mul,star_star,star_intCast]
  ring

/-- At the square norm of the free block squared, both signed errors vanish
in the same split component. -/
theorem free_line_component {D : PrimeWords} {I : Indices} {b : Bool} {σ : Fin 4 → Bool}
    (L : FitsFreeLine D I b σ) :
    let s := Coupled.activePrime D b
    let E := errors (signedFree D I b σ)
    ∃ f : G →+* ZMod ((s^2)^2), f (star ((freeGen D b)^4))=0 ∧ f E.1=0 ∧ f E.2=0 := by
  obtain ⟨hp,odd,N⟩ := free_prime_data D b
  let s := Coupled.activePrime D b
  let z := star (freeGen D b)
  have nz : normZ z=(s:ℤ) := (normZ_star _).trans N
  have zp := primitive_gaussian_power hp odd nz 2
  have zn : normZ (z^2)=(s:ℤ)^2 := by rw [normZ_pow,nz]
  have zo : Odd (normZ (z^2)) := by rw [zn]; exact (odd_prime odd).pow
  obtain ⟨P⟩ := EFERunge.component_at_divisor zp zo (s:=s^2)
    (by simpa only [zn,Nat.cast_pow] using (dvd_refl ((s:ℤ)^2)))
  obtain ⟨m,n,A,B⟩ := L
  have Z : P.f (star ((freeGen D b)^4))=0 := by
    simpa only [map_pow,←pow_mul,star_pow,z] using P.kill
  refine ⟨P.f,Z,?_,?_⟩
  · rw [A,map_mul,Z,mul_zero]
  · rw [B,map_mul,Z,mul_zero]

#print axioms primitive_line_iff
#print axioms free_line_of_layout
#print axioms free_line_component
end ThreePrimeResidual.CubedContent.SingleStar
