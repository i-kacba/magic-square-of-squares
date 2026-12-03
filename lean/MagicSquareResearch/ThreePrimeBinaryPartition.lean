import MagicSquareResearch.ThreePrimeBinaryOrbit

/-! Disjointness and exactness of the labeled, ordered-pair binary catalogue. -/
namespace ThreePrimeResidual.Physical.Binary

private def number (w : Fin 4 → K) :=
  (lookup (signature w)).map (fun h => h/24)

private def w (n : Fin 28) (h : Fin 24) (j : Fin 4) := index (named n h j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem readback : ∀ (n : Fin 28) (h : Fin 24), number (w n h)=some n.val ∧
    accepted (w n h 0) (w n h 1) (w n h 2) (w n h 3)=true := by
  intro n
  fin_cases n <;> decide +kernel

/-- Two switching witnesses for the same ordered pair of projective pairs
necessarily name the same class. -/
theorem orbit_unique (n n' : Fin 28) (h h' : Fin 24)
    (eq : signature (w n h)=signature (w n' h')) : n=n' := by
  have E : number (w n h)=number (w n' h') := by unfold number; rw [eq]
  rw [(readback n h).1,(readback n' h').1] at E
  exact Fin.ext (Option.some.inj E)

theorem each_accepted (n : Fin 28) (h : Fin 24) :
    let k := fun j => index (named n h j)
    accepted (k 0) (k 1) (k 2) (k 3)=true := (readback n h).2

#print axioms orbit_unique
#print axioms each_accepted
end ThreePrimeResidual.Physical.Binary
