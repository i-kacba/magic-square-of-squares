import MagicSquareResearch.EFERungeBDExplicit

namespace ThreePrimeResidual.EFERungeBD
open FullPrime EFEFullPrime

def pTest {R : Type*} [CommRing R] (d s t v : Bool) (w : R) : R :=
  let S := signed s (1:R)
  let T := signed t (1:R)
  let V := signed v (1:R)
  if d then
    let K : R := if s then (if v then 49 else 79) else (if v then 241 else 15)
    2*S*V*w^2+K^2
  else (w-44*T*V)^2+(if s then -64 else 484)

def rTest {R : Type*} [CommRing R] (d s t v : Bool) (w : R) : R :=
  let S := signed s (1:R)
  let T := signed t (1:R)
  let V := signed v (1:R)
  if d then
    let a := 16*(2-V)
    let E := a-8*S*(2-V)*V+7*S*V
    let G := -S*a+56*(2-V)*V+V-4
    (w^2+2*S*E*G)^2+S*(E^2-S*G^2)^2
  else
    let A := 4*w-60*T*V
    let B := V*(140-3*S)
    let C := 8*S*T*V*(21+12*S)
    4*A^3-2*S*T*B^3-C^3-6*S*T*A*B*C

end ThreePrimeResidual.EFERungeBD
