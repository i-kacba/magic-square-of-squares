import MagicSquareResearch.EFEPhaseTorus

/-! Exact identities clearing the finite boundary poles of four A/C functions. -/
namespace ThreePrimeResidual.EFERunge.AC

section
variable {R : Type*} [CommRing R]

def curveAppp (x y : R) := -y-y^3+2*x*y^2-2*x^2*y+2*x^3+x^3*y^2-x^4*y-2*x^4*y^3+2*x^5*y^2-2*x^6*y+x^7+x^7*y^2
def hAppp (x y : R) := 81*y+352*y^3+428*x+4*x*y^2-312*x^2*y-192*x^3-176*x^3*y^2-720*x^4*y+704*x^4*y^3+712*x^5+712*x^5*y^2
def chartXAppp (x y : R) := -996*y+412*y^3+1408*y^5+2008*x*y^2-2800*x*y^4-2184*x^2*y+2592*x^2*y^3+1992*x^3-700*x^3*y^2-704*x^3*y^4-700*x^4*y-1296*x^4*y^3+2816*x^4*y^5+384*x^5+2184*x^5*y^2-2784*x^5*y^4-2087*x^6*y+2048*x^6*y^3
theorem identityXAppp (x y : R) :
    x^6*y^0*hAppp x y = chartXAppp x y +
      (-996+1408*y^2+16*x*y-192*x^2+704*x^3*y+712*x^4)*curveAppp x y := by
  unfold hAppp chartXAppp curveAppp
  ring
#print axioms identityXAppp
def chartYAppp (x y : R) := 271*y-822*x*y^2+142*x^2*y-542*x^3-551*x^3*y^2+357*x^4*y+800*x^5+570*x^5*y^2-654*x^6*y+789*x^7-5*x^7*y^2-798*x^8*y+576*x^9+1196*x^9*y^2-972*x^10*y+530*x^11+706*x^11*y^2-176*x^12*y+88*x^13+88*x^13*y^2
theorem identityYAppp (x y : R) :
    x^0*y^2*hAppp x y = chartYAppp x y +
      (271-352*y^2-708*x*y-400*x^2-176*x^3*y-530*x^4-88*x^6)*curveAppp x y := by
  unfold hAppp chartYAppp curveAppp
  ring
#print axioms identityYAppp

def curveAppm (x y : R) := -y^2-y^4+x*y-x*y^3+x^3*y^3-2*x^4+2*x^4*y^4-x^5*y+x^7*y-x^7*y^3+x^8+x^8*y^2
def hAppm (x y : R) := 209*y+416*y^3-844*x+60*x*y^2-408*x^2*y+32*x^3-208*x^3*y^2+592*x^4*y-832*x^4*y^3+712*x^5+712*x^5*y^2
def chartXAppm (x y : R) := 580*y^2-332*y^4-1032*y^6-120*y^8-580*x*y+1764*x*y^3-640*x*y^5-240*x*y^7-240*x^2*y^2+304*x^2*y^4-240*x^2*y^6-32*x^3*y-548*x^3*y^3+672*x^3*y^5+120*x^3*y^7+1160*x^4-992*x^4*y^2-1080*x^4*y^4+1944*x^4*y^6+240*x^4*y^8+412*x^5*y-472*x^5*y^3-544*x^5*y^5+240*x^5*y^7+64*x^6+32*x^6*y^2-64*x^6*y^4+240*x^6*y^6-579*x^7*y+1076*x^7*y^3-552*x^7*y^5-120*x^7*y^7
theorem identityXAppm (x y : R) :
    x^7*y^0*hAppm x y = chartXAppm x y +
      (580-912*y^2-120*y^4+272*x*y-120*x*y^3+32*x^2-120*x^2*y^2-120*x^3*y+712*x^4)*curveAppm x y := by
  unfold hAppm chartXAppm curveAppm
  ring
#print axioms identityXAppm
def chartYAppm (x y : R) := 207*y^2-207*x*y+135*x*y^3-304*x^2*y^2-52*x^3*y-331*x^3*y^3+414*x^4-238*x^4*y^2+533*x^5*y+630*x^5*y^3+104*x^6+252*x^6*y^2-467*x^7*y+133*x^7*y^3+565*x^8-355*x^8*y^2-22*x^9*y-200*x^9*y^3-260*x^10+156*x^10*y^2-282*x^11*y+594*x^11*y^3-386*x^12-386*x^12*y^2+104*x^13*y-104*x^13*y^3+104*x^14+104*x^14*y^2
theorem identityYAppm (x y : R) :
    x^0*y^3*hAppm x y = chartYAppm x y +
      (207-416*y^2+356*x*y+52*x^2-208*x^3*y+386*x^4-104*x^6)*curveAppm x y := by
  unfold hAppm chartYAppm curveAppm
  ring
#print axioms identityYAppm

def curveCmpp (x y : R) := y^2-2*y^4-x*y+x*y^3-x^3*y^3-x^4+x^4*y^4+x^5*y-x^7*y+x^7*y^3+2*x^8-x^8*y^2
def hCmpp (x y : R) := 13*y+10*y^3+52*x-9*x*y^2+12*x^2*y+16*x^3-5*x^3*y^2+8*x^4*y-5*x^4*y^3-4*x^5+2*x^5*y^2
def chartXCmpp (x y : R) := -25*y^2+38*y^4+21*y^6+6*y^8+25*x*y-24*x*y^3+10*x*y^5+3*x*y^7+3*x^2*y^2+5*x^2*y^4+3*x^2*y^6+8*x^3*y+17*x^3*y^3+15*x^3*y^5+3*x^3*y^7+25*x^4+17*x^4*y^2-18*x^4*y^4-9*x^4*y^6-3*x^4*y^8-16*x^5*y+x^5*y^3-11*x^5*y^5-3*x^5*y^7+8*x^6-8*x^6*y^2-8*x^6*y^4-3*x^6*y^6+33*x^7*y-8*x^7*y^3-12*x^7*y^5-3*x^7*y^7
theorem identityXCmpp (x y : R) :
    x^7*y^0*hCmpp x y = chartXCmpp x y +
      (25+12*y^2+3*y^4+11*x*y+3*x*y^3+8*x^2+3*x^2*y^2+3*x^3*y-2*x^4)*curveCmpp x y := by
  unfold hCmpp chartXCmpp curveCmpp
  ring
#print axioms identityXCmpp
def chartYCmpp (x y : R) := 9*y^2-9*x*y+54*x*y^3+7*x^2*y^2-5*x^3*y+7*x^3*y^3-9*x^4+7*x^4*y^2+4*x^5*y+3*x^5*y^3-5*x^6+3*x^6*y^2-4*x^7*y+2*x^7*y^3+11*x^8-2*x^8*y^2-2*x^9*y+2*x^9*y^3+5*x^10-12*x^11*y+12*x^11*y^3+14*x^12-7*x^12*y^2-5*x^13*y+5*x^13*y^3+10*x^14-5*x^14*y^2
theorem identityYCmpp (x y : R) :
    x^0*y^3*hCmpp x y = chartYCmpp x y +
      (-9-5*y^2+2*x*y-5*x^2+5*x^3*y-7*x^4-5*x^6)*curveCmpp x y := by
  unfold hCmpp chartYCmpp curveCmpp
  ring
#print axioms identityYCmpp

def curveCmmm (x y : R) := -y-2*y^3+x*y^2-x^2*y+x^3+x^3*y^2-x^4*y-x^4*y^3+x^5*y^2-x^6*y+2*x^7+x^7*y^2
def hCmmm (x y : R) := -9*y+2*y^3+8*x+5*x*y^2+x^3*y^2+x^4*y^3+4*x^5+2*x^5*y^2
def chartXCmmm (x y : R) := 3*y+7*y^3+2*y^5-2*x*y^2+x*y^4+3*x^2*y-3*x^3-2*x^3*y^2+x^3*y^4+4*x^4*y+6*x^4*y^3+x^4*y^5-3*x^5*y^2-5*x^6*y+x^6*y^3
theorem identityXCmmm (x y : R) :
    x^6*y^0*hCmmm x y = chartXCmmm x y +
      (3+y^2+x*y+x^3*y+2*x^4)*curveCmmm x y := by
  unfold hCmmm chartXCmmm curveCmmm
  ring
#print axioms identityXCmmm
def chartYCmmm (x y : R) := 5*y+4*x^2*y-5*x^3-7*x^3*y^2+3*x^4*y+x^5-6*x^7-x^7*y^2+3*x^9+5*x^9*y^2-3*x^10*y+8*x^11+5*x^11*y^2-x^12*y+2*x^13+x^13*y^2
theorem identityYCmmm (x y : R) :
    x^0*y^2*hCmmm x y = chartYCmmm x y +
      (5-y^2-3*x*y-x^2-x^3*y-4*x^4-x^6)*curveCmmm x y := by
  unfold hCmmm chartYCmmm curveCmmm
  ring
#print axioms identityYCmmm

end
end ThreePrimeResidual.EFERunge.AC
