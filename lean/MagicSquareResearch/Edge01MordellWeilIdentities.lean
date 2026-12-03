import MagicSquareResearch.Edge01MordellWeilTangent
import MagicSquareResearch.Edge01MordellWeilForms

/-! Ideal membership certificates for the four quartics and the Kummer equation. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1500000 in
theorem ordinary_value0 {s p a b : ℚ}
    (R : rem0 s p=a^2-p*b^2) (Q : rem1 s p=2*a*b+s*b^2) :
    d0 1 s p (fourth s p b)=4*factor*((rawT s p a b)^2/F^3) := by
  unfold rem0 at R
  unfold rem1 at Q
  simp only [d0,fourth,factor,rawT,quot0,quot1,F,B₃]
  linear_combination (62610240*s^4-108416/9*b^2*s-83480320*s^2*p-87193568*s^2
      +83480320/3*p^2
      +174387136/3*p+455359916/15)*R+(-20870080/3*s^5
      +13552/9*b^2*s^2+166960640/3*s^3*p+54208/9*a*b*s+87193568/3*s^3-27104/9*b^2*p-41740160*s*p^2-141548/45*b^2-174387136/3*s*p-227686316/15*s)*Q

set_option maxHeartbeats 1500000 in
theorem ordinary_value1 {s p a b : ℚ}
    (R : rem0 s p=a^2-p*b^2) (Q : rem1 s p=2*a*b+s*b^2) :
    d1 1 s p (fourth s p b)=4*factor*((F*(norm2 s p a b)^2-2*(rawT s p a b)*(rawL s p a b))/F^3) := by
  unfold rem0 at R
  unfold rem1 at Q
  simp only [d1,fourth,factor,rawT,rawL,norm2,quot0,quot1,F,B₃]
  linear_combination (-41740160*s^5+27104/3*b^2*s^2+166960640*s^3*p
      +108416/9*a*b*s
      +348774272/3*s^3-108416/9*b^2*p-166960640/3*s*p^2+54208/9*a^2-141548/45*b^2
      -348774272/3*s*p-910719832/15*s)*R+(-20870080/3*s^6
      -41740160*s^4*p
      +44/135*b^4+27104/9*a*b*s^2+10899196*s^4
      +135520/9*b^2*s*p+354791360/3*s^2*p^2+35387/9*b^2*s+108416/9*a*b*p+141689548*s^2*p-70774/45*a*b
      +227676779/15*s^2-10899196/3*p^2-22770539/3*p
      -3963344)*Q

set_option maxHeartbeats 1500000 in
theorem ordinary_value2 {s p a b : ℚ}
    (R : rem0 s p=a^2-p*b^2) (Q : rem1 s p=2*a*b+s*b^2) :
    d2 1 s p (fourth s p b)=4*factor*(((rawL s p a b)^2+2*b*(rawT s p a b)*(norm2 s p a b)-2*F*s*(norm2 s p a b)^2)/F^3) := by
  unfold rem0 at R
  unfold rem1 at Q
  simp only [d2,fourth,factor,rawT,rawL,norm2,quot0,quot1,F,B₃]
  linear_combination (20870080/3*s^6+27104/9*b^2*s^3
      -166960640/3*s^4*p-44/45*b^4-54208/9*a*b*s^2-87193568/3*s^4+166960640*s^2*p^2-108416/9*a^2*s-283096/45*b^2*s+108416/9*a*b*p+348774272/3*s^2*p-166960640/3*p^3-566192/45*a*b+455359916/15*s^2-348774272/3*p^2-60712960*p)*R+(-13552/9*b^2*s^4+44/135*b^4*s-27104/9*a*b*s^3
      +13552/3*b^2*s^2*p-146090560/3*s^3*p^2+176/135*a*b^3+141548/45*b^2*s^2
      +54208/9*b^2*p^2+333921280/3*s*p^3+283096/45*a*b*s
      -7589120*s^3-108416/9*a^2*p-141548/45*b^2*p+305177488/3*s*p^2+9856/3*b^2+15853376*s)*Q

set_option maxHeartbeats 1500000 in
theorem ordinary_value3 {s p a b : ℚ}
    (R : rem0 s p=a^2-p*b^2) (Q : rem1 s p=2*a*b+s*b^2) :
    d3 1 s p (fourth s p b)=4*factor*(rawFourth s p a b) := by
  unfold rem0 at R
  unfold rem1 at Q
  simp only [d3,fourth,factor,rawFourth,rawT,rawL,norm2,quot0,quot1,F,B₃]
  linear_combination (41740160/3*s^7-27104/9*b^2*s^4
      +83480320/3*s^5*p-87193568*s^5
      -135520/9*b^2*s^2*p-176/135*a*b^3+54208/9*a^2*s^2+566192/45*b^2*s^2+697548544/3*s^3*p
      -108416/9*b^2*p^2-417401600/3*s*p^3
      +1132384/45*a*b*s+910719832/5*s^3+108416/9*a^2*p-283096/15*b^2*p-348774272*s*p^2
      +566192/45*a^2-15523778/1575*b^2-1669657264/5*s*p-66586038626/525*s)*R+(-26087600*s^8+98252/9*b^2*s^5+109567920*s^6*p
      -154/135*b^4*s^2+115192/9*a*b*s^4+316076684/3*s^6-176176/9*b^2*s^3*p-286963600/3*s^4*p^2-352/135*a*b^3*s-70774/3*b^2*s^3
      -88/135*b^4*p-54208/3*a*b*s^2*p-272479900*s^4*p-54208/9*b^2*s*p^2
      +83480320/3*s^2*p^3+3217/9450*b^4-990836/45*a*b*s^2-1508391643/15*s^4+54208/9*a^2*s*p
      +141548/15*b^2*s*p+108416/9*a*b*p^2
      +370572664/3*s^2*p^2
      -83480320/3*p^4
      +3104929/1260*b^2*s+566192/45*a*b*p
      +626124653/5*s^2*p-174387136/3*p^3+5174689/3150*a*b+929713/700*s^2-398451053/15*p^2+16645115087/2100*p+20698756/5)*Q

set_option maxHeartbeats 1500000 in
theorem surface_on_quadratic {s p a b : ℚ}
    (R : rem0 s p=a^2-p*b^2) (Q : rem1 s p=2*a*b+s*b^2) :
    surface 1 s p (fourth s p b)=0 := by
  unfold rem0 at R
  unfold rem1 at Q
  simp only [surface,fourth]
  linear_combination (-4/9*b^2)*R+(1540/3*s^4
      -1/9*b^2*s
      -1540*s^2*p+2/9*a*b-3217/3*s^2
      +1540/3*p^2+3217/3*p
      +560)*Q

theorem surface_chart {A : Chart} (H : Reduced A) :
    surface (coordinates A 0) (coordinates A 1) (coordinates A 2) (coordinates A 3)=0 := by
  by_cases h : A.u.natDegree=2
  · obtain ⟨R,Q⟩ := chart_relations H h
    simp only [coordinates,if_pos h]
    exact surface_on_quadratic R Q
  · by_cases j : A.u.natDegree=1 <;> simp [coordinates,h,j,surface]; ring

#print axioms surface_chart
#print axioms ordinary_value3
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
