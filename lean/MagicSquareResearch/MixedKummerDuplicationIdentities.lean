import MagicSquareResearch.MixedKummerDuplicationResidual

/-! Polynomial certificates in the two equations of a quadratic Mumford chart. -/
namespace MagicSquareCenter.MixedKummerDuplication
open MixedMordellWeil
noncomputable section

set_option maxHeartbeats 1500000 in
theorem input_values {s p a b : ℚ} (R : rem0 s p=a^2-p*b^2)
    (Q : rem1 s p=2*a*b+s*b^2) :
    delta ![1,s,p,fourth s p b]=![4*(rawT s p a b)^2,
      4*((norm2 s p a b)^2-2*(rawT s p a b)*(rawL s p a b)),
      4*((rawL s p a b)^2+2*b*(rawT s p a b)*(norm2 s p a b)+(16-2*s)*(norm2 s p a b)^2),
      rawFourth s p a b] := by
  unfold rem0 at R; unfold rem1 at Q
  funext j; fin_cases j
  · change delta1 1 s p (fourth s p b)=4*(rawT s p a b)^2
    simp only [delta1,fourth,rawT,rawL,norm2,quot0,quot1]
    linear_combination (36*s^4-32*b^2*s-768*s^3-48*s^2*p+256*b^2+7120*s^2+512*s*p+16*p^2-32256*s-2016*p+63504)*R+(-4*s^5+4*b^2*s^2+128*s^4+32*s^3*p+16*a*b*s-64*b^2*s-2032*s^3-8*b^2*p-576*s^2*p-24*s*p^2-128*a*b+504*b^2+15808*s^2+4064*s*p+192*p^2-58376*s-7424*p-40384)*Q
  · change delta2 1 s p (fourth s p b)=4*((norm2 s p a b)^2-2*(rawT s p a b)*(rawL s p a b))
    simp only [delta2,fourth,rawT,rawL,norm2,quot0,quot1]
    linear_combination (-24*s^5+24*b^2*s^2+640*s^4+96*s^3*p+32*a*b*s-256*b^2*s-8128*s^3-32*b^2*p-1792*s^2*p-32*s*p^2+16*a^2+504*b^2+46464*s^2+12224*s*p+256*p^2-106528*s-32256*p-80640)*R+(-4*s^6+128*s^5-24*s^4*p+4*b^4+8*a*b*s^2-1402*s^4+40*b^2*s*p+640*s^3*p+68*s^2*p^2-630*b^2*s+6048*s^3+32*a*b*p-256*b^2*p-9010*s^2*p-1024*s*p^2+252*a*b-640*b^2+15880*s^2+50496*s*p+4222*p^2+50400*s-58884*p+25726)*Q
  · change delta3 1 s p (fourth s p b)=4*((rawL s p a b)^2+2*b*(rawT s p a b)*(norm2 s p a b)+(16-2*s)*(norm2 s p a b)^2)
    simp only [delta3,fourth,rawT,rawL,norm2,quot0,quot1]
    linear_combination (4*s^6+8*b^2*s^3-128*s^5-12*b^4-16*a*b*s^2-128*b^2*s^2+2032*s^4-32*b^2*s*p-32*a^2*s+1008*b^2*s-15488*s^3-32*a*b*p+256*a^2+2016*a*b-640*b^2+53264*s^2+80640*s+25600)*R+(-4*b^2*s^4+4*b^4*s-8*a*b*s^3+64*b^2*s^3+12*b^2*s^2*p+4*s^3*p^2+16*a*b^3+128*a*b*s^2-504*b^2*s^2-128*b^2*s*p-16*b^2*p^2-64*s^2*p^2-1008*a*b*s-320*b^2*s-4*s^3+504*b^2*p+504*s*p^2-640*a*b+8*b^2+64*s^2+320*p^2-504*s-320)*Q
  · change delta4 1 s p (fourth s p b)=rawFourth s p a b
    simp only [delta4,fourth,rawFourth,rawT,rawL,norm2,quot0,quot1]
    linear_combination (8*s^7-8*b^2*s^4-384*s^6+384*b^2*s^3+9168*s^5-24*b^2*s^2*p+512*s^4*p+48*s^3*p^2-16*a*b^3-128*b^4+16*a^2*s^2-6112*b^2*s^2-133056*s^4+32*a*b*s*p-256*b^2*s*p-14176*s^3*p-32*b^2*p^2-2048*s^2*p^2-96*s*p^3-512*a^2*s-4032*a*b*s+52224*b^2*s+1226848*s^3+32*a^2*p-1536*a*b*p-1072*b^2*p+182144*s^2*p+22304*s*p^2+1280*p^3+2080*a^2+33536*a*b-147480*b^2-6665984*s^2-782528*s*p-95744*p^2+17190848*s+2279936*p+5899520)*R+(-15*s^8+29*b^2*s^5+592*s^7+63*s^6*p-14*b^4*s^2+34*a*b*s^4-704*b^2*s^4-11334*s^6-52*b^2*s^3*p-2016*s^5*p-71*s^4*p^2-32*a*b^3*s+128*b^4*s-768*a*b*s^3+7876*b^2*s^3+123824*s^5-8*b^4*p-48*a*b*s^2*p+896*b^2*s^2*p+29930*s^4*p+2304*s^3*p^2+48*s^2*p^3+256*a*b^3-252*b^4+7624*a*b*s^2-38720*b^2*s^2-809525*s^4+512*a*b*s*p-5608*b^2*s*p-240064*s^3*p+32*a*b*p^2-768*b^2*p^2-26780*s^2*p^2-2048*s*p^3-16*p^4-30976*a*b*s+64006*b^2*s+2834336*s^3+768*a^2*p-2016*a*b*p+16768*b^2*p+1061442*s^2*p+160640*s*p^2+14304*p^3+21508*a*b+40448*b^2-3455488*s^2-2255168*s*p-44558*p^2-5956448*s+1354500*p-1602046)*Q

#print axioms input_values
end
end MagicSquareCenter.MixedKummerDuplication
