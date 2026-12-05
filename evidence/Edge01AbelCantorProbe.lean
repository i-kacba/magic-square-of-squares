import Edge01AbelResidue
open Polynomial
example : (X^2+(43:(ZMod 1849)[X])*X-1849)*(X-1)=X^3+42*X^2-43*X := by
  decide +kernel
example : (X^2+(43:(ZMod 1849)[X])*X-1849).coeff 1=43 := by decide +kernel

