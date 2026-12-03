import MagicSquareResearch.EdgeFiniteIntegralModel

/-! The first individual square test at the three finite numerator divisors. -/
namespace MagicSquares.Witness.EdgeSieve.FinitePole.Coordinates

theorem finite_square_classes {s : Coordinates} (eq : s.equations) (tests : s.tests)
    {p : ℕ} (hp : p.Prime) (res : p%8=1) (dn : (s.D:ZMod p)≠0) :
    ((s.A:ZMod p)=0 → IsSquare (-945:ZMod p)) ∧
    ((s.B:ZMod p)=0 → IsSquare (-385:ZMod p)) ∧
    ((s.C:ZMod p)=0 → IsSquare (1785:ZMod p)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := s.A
  let B : ZMod p := s.B
  let C : ZMod p := s.C
  let D : ZMod p := s.D
  have E := congrArg (fun z : ℤ => (z:ZMod p)) eq.1
  have F := congrArg (fun z : ℤ => (z:ZMod p)) eq.2
  push_cast at E F
  change 77*A^4+3*D^4=5*B^4 at E
  change 17*A^4+63*D^4=5*C^4 at F
  obtain ⟨w,W⟩ := tests.1.exists_sq
  have test := congrArg (fun z : ℤ => (z:ZMod p)) W
  dsimp only [K,N] at test
  push_cast at test
  change 1250*(D*A*B*C)^2+5*(1309*A^8-189*D^8)=(w:ZMod p)^2 at test
  have h120 : (120:ZMod p)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 120 p).mp z
    have le := Nat.le_of_dvd (by decide : 0<120) d
    have tab : ∀ i : Fin 121, i.val.Prime → i.val%8=1 → ¬i.val∣120 := by decide +kernel
    exact tab ⟨p,by omega⟩ hp res d
  refine ⟨?_,?_,?_⟩
  · intro hn
    change A=0 at hn
    rw [hn] at test
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(w:ZMod p)/D^4,?_⟩
    field_simp [show D≠0 from dn]
    linear_combination test
  · intro hn
    change B=0 at hn
    rw [hn] at test E
    have z : 77*A^4= -3*D^4 := by linear_combination E
    have sq := congrArg (fun x : ZMod p => x^2) z
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨77*(w:ZMod p)/(120*D^4),?_⟩
    field_simp [h120,show D≠0 from dn]
    linear_combination 5929*test-6545*sq
  · intro hn
    change C=0 at hn
    rw [hn] at test F
    have z : 17*A^4= -63*D^4 := by linear_combination F
    have sq := congrArg (fun x : ZMod p => x^2) z
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨17*(w:ZMod p)/(120*D^4),?_⟩
    field_simp [h120,show D≠0 from dn]
    linear_combination 289*test-6545*sq

#print axioms finite_square_classes
end MagicSquares.Witness.EdgeSieve.FinitePole.Coordinates
