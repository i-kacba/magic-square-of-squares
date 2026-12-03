import MagicSquareResearch.EFESaturatedCertificateCore

namespace ThreePrimeResidual.EFESaturatedCertificate

set_option maxHeartbeats 2000000 in
/-- Gaussian cofactor of the signed cross product in the eight axial cases. -/
def quotient {R : Type*} [CommRing R] (first s t v : Bool) (A U C V : R) : R :=
  match first, s, t, v with
  | true, false, false, false => -A^7*C^3 - A^7*C*V^2 + 2*A^6*U*C^2*V - 2*A^5*U^2*C*V^2 + A^4*U^3*C^2*V + 2*A^4*U^3*V^3 - 2*A^3*U^4*C^3 - A^3*U^4*C*V^2 + 2*A^2*U^5*C^2*V - 2*A*U^6*C*V^2 + U^7*C^2*V + U^7*V^3
  | true, false, false, true => 0
  | true, false, true, false => -A^7*C^3 - A^7*C*V^2 - 2*A^6*U*C^2*V - 2*A^5*U^2*C*V^2 - A^4*U^3*C^2*V - 2*A^4*U^3*V^3 - 2*A^3*U^4*C^3 - A^3*U^4*C*V^2 - 2*A^2*U^5*C^2*V - 2*A*U^6*C*V^2 - U^7*C^2*V - U^7*V^3
  | true, false, true, true => 0
  | true, true, false, false => 0
  | true, true, false, true => A^7*C^3 - A^7*C*V^2 + 2*A^6*U*C^2*V + 2*A^5*U^2*C*V^2 - A^4*U^3*C^2*V + 2*A^4*U^3*V^3 + 2*A^3*U^4*C^3 - A^3*U^4*C*V^2 + 2*A^2*U^5*C^2*V + 2*A*U^6*C*V^2 - U^7*C^2*V + U^7*V^3
  | true, true, true, false => 0
  | true, true, true, true => A^7*C^3 - A^7*C*V^2 - 2*A^6*U*C^2*V + 2*A^5*U^2*C*V^2 + A^4*U^3*C^2*V - 2*A^4*U^3*V^3 + 2*A^3*U^4*C^3 - A^3*U^4*C*V^2 - 2*A^2*U^5*C^2*V + 2*A*U^6*C*V^2 + U^7*C^2*V - U^7*V^3
  | false, false, false, false => 0
  | false, false, false, true => -2*A^7*C^3 + A^7*C*V^2 - A^6*U*C^2*V - A^5*U^2*C*V^2 + A^4*U^3*C^2*V - A^4*U^3*V^3 - A^3*U^4*C^3 + A^3*U^4*C*V^2 - A^2*U^5*C^2*V - A*U^6*C*V^2 + U^7*C^2*V - 2*U^7*V^3
  | false, false, true, false => 0
  | false, false, true, true => -2*A^7*C^3 + A^7*C*V^2 + A^6*U*C^2*V - A^5*U^2*C*V^2 - A^4*U^3*C^2*V + A^4*U^3*V^3 - A^3*U^4*C^3 + A^3*U^4*C*V^2 + A^2*U^5*C^2*V - A*U^6*C*V^2 - U^7*C^2*V + 2*U^7*V^3
  | false, true, false, false => 0
  | false, true, false, true => 2*A^7*C^3 + A^7*C*V^2 + A^6*U*C^2*V + A^5*U^2*C*V^2 + A^4*U^3*C^2*V + A^4*U^3*V^3 + A^3*U^4*C^3 + A^3*U^4*C*V^2 + A^2*U^5*C^2*V + A*U^6*C*V^2 + U^7*C^2*V + 2*U^7*V^3
  | false, true, true, false => 0
  | false, true, true, true => 2*A^7*C^3 + A^7*C*V^2 - A^6*U*C^2*V + A^5*U^2*C*V^2 - A^4*U^3*C^2*V - A^4*U^3*V^3 + A^3*U^4*C^3 + A^3*U^4*C*V^2 - A^2*U^5*C^2*V + A*U^6*C*V^2 - U^7*C^2*V - 2*U^7*V^3

end ThreePrimeResidual.EFESaturatedCertificate
