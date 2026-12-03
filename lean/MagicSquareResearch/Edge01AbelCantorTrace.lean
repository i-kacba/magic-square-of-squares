import MagicSquareResearch.Edge01AbelCantorInitial
import MagicSquareResearch.Edge01AbelCantorReflect

/-! Generated from the modular trace. The resulting equality is in the
rational affine class group, with no rank or Abel reciprocity premise. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

open Polynomial Edge01Abel Reflect
open MagicSquareCenter.MixedCantorLog (poly)
noncomputable section

private theorem poly_quadratic (a b : M) : poly [a,b,1]=quadratic a b := by
  simp only [poly,quadratic,map_one,mul_zero,add_zero,mul_one,pow_two]
  ring

private theorem poly_linear (a b : M) : poly [a,b]=linear a b := by
  simp only [poly,linear,zero_mul,add_zero,mul_comm X]

private theorem poly_constant (a : M) : poly [a]=C a := by
  simp only [poly,mul_zero,add_zero]

private theorem poly_X : poly [0,1]=(X:M[X]) := by simp [poly]
private theorem poly_zero : poly ([]:List M)=0 := rfl
private theorem poly_two : poly ([2]:List M)=2 := by rw [poly_constant,map_ofNat]

private theorem poly_model : poly ([0,5040,0,-9651,0,4620]:List M)=modelM := by
  unfold modelM Edge01SquareDisk.curvePolynomial
  simp only [poly,map_zero,map_neg,zero_add,mul_zero,add_zero,map_ofNat,pow_two]
  ring

private theorem poly_subtract {S : Type*} [Ring S] (a b : List S) :
    poly (addList a (b.map (-·)))=poly a-poly b := by
  rw [poly_add,poly_neg,sub_eq_add_neg]

macro "cantor_poly" : tactic => 
  `(tactic| simp only [pow_two,←poly_model,←poly_two,←poly_X,←poly_quadratic,
    ←poly_linear,←poly_constant,←poly_zero,←poly_mul,←poly_subtract,←poly_add,←poly_neg]
    <;> exact eq_of_check (by decide +kernel))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem exact_anchor_chart :
    ∃ C : IntegralChart, C.u.natDegree=2 ∧
      C.u.map reduction=quadratic 0 85 ∧ C.v.map reduction=linear 1118 1551 ∧
      chartClass C.exact=(483:ℕ) • chartClass seed+chartClass branch := by
  let p := chartClass seed
  let w := chartClass branch
  have two : w+w=0 := twice_branch
  obtain ⟨dg_branch,ux_branch,vx_branch⟩ := integralBranch_data
  have cc_branch : chartClass integralBranch.exact=w := by rw [integralBranch_eq]
  obtain ⟨dg_d1Branch,ux_d1Branch,vx_d1Branch⟩ := integralTranslated_data
  have cc_d1Branch : chartClass integralTranslated.exact=p+w := by
    rw [integralTranslated_eq,translated_seed_class,add_comm]
  obtain ⟨dg_d2,ux_d2,vx_d2⟩ := integralDouble_data
  have cc_d2 : chartClass integralDouble.exact=(2:ℕ) • p := by
    rw [integralDouble_eq,double_seed_class,two_nsmul]
  obtain ⟨d2Branch,dg_d2Branch,ux_d2Branch,vx_d2Branch,add_d2Branch⟩ :=
    certified_secant integralBranch integralDouble (Or.inl dg_branch) dg_d2
      (q₀:=(poly ([]:List M))) (q₁:=(poly ([1060]:List M))) (W:=(poly ([0, 1066, 786]:List M))) (t:=(poly ([1063]:List M)))
      (r₀:=0) (r₁:=1) (i:=1) (s₀:=1066) (s₁:=786)
      (α:=1682) (β:=94) (γ:=17) (δ:=707) (c:=922) (k:=1109)
      ux_branch vx_branch ux_d2 vx_d2
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d2Branch : chartClass d2Branch.exact=(2:ℕ) • p+w := by
    rw [add_d2Branch,cc_branch,cc_d2]
    abel
  obtain ⟨d3,dg_d3,ux_d3,vx_d3,add_d3⟩ :=
    certified_secant integralTranslated d2Branch (Or.inr dg_d1Branch) dg_d2Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1066]:List M))) (W:=(poly ([0, 951, 747, 154]:List M))) (t:=(poly ([1187, 1695]:List M)))
      (r₀:=167) (r₁:=1754) (i:=1513) (s₀:=901) (s₁:=154)
      (α:=1489) (β:=829) (γ:=201) (δ:=573) (c:=321) (k:=1705)
      ux_d1Branch vx_d1Branch ux_d2Branch vx_d2Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d3 : chartClass d3.exact=(3:ℕ) • p := by
    rw [add_d3,cc_d1Branch,cc_d2Branch]
    calc
      _ = (3:ℕ) • p+(w+w) := by abel
      _ = _ := by rw [two,add_zero]
  obtain ⟨d4,dg_d4,ux_d4,vx_d4,add_d4⟩ :=
    certified_tangent integralDouble dg_d2 (Q:=(poly ([1619, 511, 1844, 922]:List M)))
      (q₀:=(poly ([]:List M))) (q₁:=(poly ([1503, 1561, 880]:List M))) (W:=(poly ([534, 1343, 479, 1345]:List M))) (t:=(poly ([13, 504]:List M)))
      (r₀:=277) (r₁:=1578) (i:=565) (s₀:=1320) (s₁:=1345)
      (α:=787) (β:=1804) (γ:=329) (δ:=129) (c:=1146) (k:=192)
      ux_d2 vx_d2 (by cantor_poly)
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d4 : chartClass d4.exact=(4:ℕ) • p := by
    rw [add_d4,cc_d2]
    abel
  obtain ⟨d7,dg_d7,ux_d7,vx_d7,add_d7⟩ :=
    certified_secant d3 d4 (Or.inr dg_d3) dg_d4
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([250]:List M))) (W:=(poly ([850, 746, 1190, 591]:List M))) (t:=(poly ([473, 1258]:List M)))
      (r₀:=702) (r₁:=874) (i:=315) (s₀:=1236) (s₁:=591)
      (α:=1451) (β:=56) (γ:=655) (δ:=106) (c:=180) (k:=113)
      ux_d3 vx_d3 ux_d4 vx_d4
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d7 : chartClass d7.exact=(7:ℕ) • p := by
    rw [add_d7,cc_d3,cc_d4]
    abel
  obtain ⟨d4Branch,dg_d4Branch,ux_d4Branch,vx_d4Branch,add_d4Branch⟩ :=
    certified_secant integralDouble d2Branch (Or.inr dg_d2) dg_d2Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1779]:List M))) (W:=(poly ([136, 207, 247, 1262]:List M))) (t:=(poly ([1397, 587]:List M)))
      (r₀:=168) (r₁:=1753) (i:=1686) (s₀:=922) (s₁:=1262)
      (α:=566) (β:=1821) (γ:=534) (δ:=658) (c:=1194) (k:=1578)
      ux_d2 vx_d2 ux_d2Branch vx_d2Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d4Branch : chartClass d4Branch.exact=(4:ℕ) • p+w := by
    rw [add_d4Branch,cc_d2,cc_d2Branch]
    abel
  obtain ⟨d8,dg_d8,ux_d8,vx_d8,add_d8⟩ :=
    certified_tangent d4Branch dg_d4Branch (Q:=(poly ([1600, 898, 1779, 922]:List M)))
      (q₀:=(poly ([]:List M))) (q₁:=(poly ([417, 1277, 1786]:List M))) (W:=(poly ([829, 325, 1507, 1411]:List M))) (t:=(poly ([368, 438]:List M)))
      (r₀:=1068) (r₁:=1316) (i:=476) (s₀:=337) (s₁:=1411)
      (α:=1715) (β:=287) (γ:=409) (δ:=825) (c:=452) (k:=45)
      ux_d4Branch vx_d4Branch (by cantor_poly)
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d8 : chartClass d8.exact=(8:ℕ) • p := by
    rw [add_d8,cc_d4Branch]
    calc
      _ = (8:ℕ) • p+(w+w) := by abel
      _ = _ := by rw [two,add_zero]
  obtain ⟨d15,dg_d15,ux_d15,vx_d15,add_d15⟩ :=
    certified_secant d7 d8 (Or.inr dg_d7) dg_d8
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([232]:List M))) (W:=(poly ([144, 1678, 1165, 1100]:List M))) (t:=(poly ([687, 749]:List M)))
      (r₀:=1585) (r₁:=1618) (i:=126) (s₀:=582) (s₁:=1100)
      (α:=1281) (β:=1770) (γ:=1782) (δ:=985) (c:=1095) (k:=1361)
      ux_d7 vx_d7 ux_d8 vx_d8
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d15 : chartClass d15.exact=(15:ℕ) • p := by
    rw [add_d15,cc_d7,cc_d8]
    abel
  obtain ⟨d30,dg_d30,ux_d30,vx_d30,add_d30⟩ :=
    certified_tangent d15 dg_d15 (Q:=(poly ([838, 137, 727, 922]:List M)))
      (q₀:=(poly ([]:List M))) (q₁:=(poly ([116, 1253, 714]:List M))) (W:=(poly ([191, 468, 1415, 325]:List M))) (t:=(poly ([865, 1524]:List M)))
      (r₀:=1715) (r₁:=121) (i:=1723) (s₀:=1204) (s₁:=325)
      (α:=490) (β:=1600) (γ:=1229) (δ:=669) (c:=1617) (k:=263)
      ux_d15 vx_d15 (by cantor_poly)
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d30 : chartClass d30.exact=(30:ℕ) • p := by
    rw [add_d30,cc_d15]
    abel
  obtain ⟨d7Branch,dg_d7Branch,ux_d7Branch,vx_d7Branch,add_d7Branch⟩ :=
    certified_secant d3 d4Branch (Or.inr dg_d3) dg_d4Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([675]:List M))) (W:=(poly ([660, 940, 1776, 1433]:List M))) (t:=(poly ([423, 416]:List M)))
      (r₀:=923) (r₁:=857) (i:=979) (s₀:=877) (s₁:=1433)
      (α:=1055) (β:=1057) (γ:=533) (δ:=589) (c:=750) (k:=249)
      ux_d3 vx_d3 ux_d4Branch vx_d4Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d7Branch : chartClass d7Branch.exact=(7:ℕ) • p+w := by
    rw [add_d7Branch,cc_d3,cc_d4Branch]
    abel
  obtain ⟨d15Branch,dg_d15Branch,ux_d15Branch,vx_d15Branch,add_d15Branch⟩ :=
    certified_secant d7Branch d8 (Or.inr dg_d7Branch) dg_d8
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1398]:List M))) (W:=(poly ([1288, 1664, 301, 1095]:List M))) (t:=(poly ([1054, 754]:List M)))
      (r₀:=1189) (r₁:=770) (i:=290) (s₀:=360) (s₁:=1095)
      (α:=1514) (β:=702) (γ:=492) (δ:=1003) (c:=976) (k:=377)
      ux_d7Branch vx_d7Branch ux_d8 vx_d8
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d15Branch : chartClass d15Branch.exact=(15:ℕ) • p+w := by
    rw [add_d15Branch,cc_d7Branch,cc_d8]
    abel
  obtain ⟨d30Branch,dg_d30Branch,ux_d30Branch,vx_d30Branch,add_d30Branch⟩ :=
    certified_secant d15 d15Branch (Or.inr dg_d15) dg_d15Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1544]:List M))) (W:=(poly ([340, 739, 194, 1503]:List M))) (t:=(poly ([95, 346]:List M)))
      (r₀:=1616) (r₁:=1068) (i:=804) (s₀:=595) (s₁:=1503)
      (α:=577) (β:=1597) (γ:=315) (δ:=1063) (c:=469) (k:=548)
      ux_d15 vx_d15 ux_d15Branch vx_d15Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d30Branch : chartClass d30Branch.exact=(30:ℕ) • p+w := by
    rw [add_d30Branch,cc_d15,cc_d15Branch]
    abel
  obtain ⟨d60Branch,dg_d60Branch,ux_d60Branch,vx_d60Branch,add_d60Branch⟩ :=
    certified_secant d30 d30Branch (Or.inr dg_d30) dg_d30Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([915]:List M))) (W:=(poly ([1301, 1759, 569, 366]:List M))) (t:=(poly ([932, 1483]:List M)))
      (r₀:=1762) (r₁:=3) (i:=1271) (s₀:=1102) (s₁:=366)
      (α:=1318) (β:=1454) (γ:=1757) (δ:=78) (c:=1021) (k:=297)
      ux_d30 vx_d30 ux_d30Branch vx_d30Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d60Branch : chartClass d60Branch.exact=(60:ℕ) • p+w := by
    rw [add_d60Branch,cc_d30,cc_d30Branch]
    abel
  obtain ⟨d120,dg_d120,ux_d120,vx_d120,add_d120⟩ :=
    certified_tangent d60Branch dg_d60Branch (Q:=(poly ([1172, 192, 1786, 922]:List M)))
      (q₀:=(poly ([]:List M))) (q₁:=(poly ([152, 416, 1767]:List M))) (W:=(poly ([421, 1441, 388, 1019]:List M))) (t:=(poly ([1445, 830]:List M)))
      (r₀:=1665) (r₁:=156) (i:=417) (s₀:=1660) (s₁:=1019)
      (α:=1584) (β:=1751) (γ:=1610) (δ:=1413) (c:=777) (k:=1147)
      ux_d60Branch vx_d60Branch (by cantor_poly)
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d120 : chartClass d120.exact=(120:ℕ) • p := by
    rw [add_d120,cc_d60Branch]
    calc
      _ = (120:ℕ) • p+(w+w) := by abel
      _ = _ := by rw [two,add_zero]
  obtain ⟨d60,dg_d60,ux_d60,vx_d60,add_d60⟩ :=
    certified_tangent d30 dg_d30 (Q:=(poly ([1706, 208, 302, 922]:List M)))
      (q₀:=(poly ([]:List M))) (q₁:=(poly ([775, 1429, 692]:List M))) (W:=(poly ([69, 962, 1125, 675]:List M))) (t:=(poly ([216, 1174]:List M)))
      (r₀:=609) (r₁:=1338) (i:=1538) (s₀:=941) (s₁:=675)
      (α:=1132) (β:=1210) (γ:=1336) (δ:=699) (c:=1078) (k:=1319)
      ux_d30 vx_d30 (by cantor_poly)
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d60 : chartClass d60.exact=(60:ℕ) • p := by
    rw [add_d60,cc_d30]
    abel
  obtain ⟨d16,dg_d16,ux_d16,vx_d16,add_d16⟩ :=
    certified_tangent d8 dg_d8 (Q:=(poly ([931, 1349, 1642, 922]:List M)))
      (q₀:=(poly ([]:List M))) (q₁:=(poly ([514, 1463, 1077]:List M))) (W:=(poly ([776, 655, 1637, 255]:List M))) (t:=(poly ([341, 1594]:List M)))
      (r₀:=818) (r₁:=1650) (i:=1189) (s₀:=563) (s₁:=255)
      (α:=1385) (β:=1806) (γ:=283) (δ:=1081) (c:=1539) (k:=1008)
      ux_d8 vx_d8 (by cantor_poly)
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d16 : chartClass d16.exact=(16:ℕ) • p := by
    rw [add_d16,cc_d8]
    abel
  obtain ⟨d31,dg_d31,ux_d31,vx_d31,add_d31⟩ :=
    certified_secant d15 d16 (Or.inr dg_d15) dg_d16
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([46]:List M))) (W:=(poly ([971, 744, 43, 985]:List M))) (t:=(poly ([624, 864]:List M)))
      (r₀:=1745) (r₁:=1813) (i:=1696) (s₀:=200) (s₁:=985)
      (α:=548) (β:=1478) (γ:=991) (δ:=1356) (c:=500) (k:=1298)
      ux_d15 vx_d15 ux_d16 vx_d16
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d31 : chartClass d31.exact=(31:ℕ) • p := by
    rw [add_d31,cc_d15,cc_d16]
    abel
  obtain ⟨d61,dg_d61,ux_d61,vx_d61,add_d61⟩ :=
    certified_secant d30 d31 (Or.inr dg_d30) dg_d31
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1664]:List M))) (W:=(poly ([940, 1042, 479, 1240]:List M))) (t:=(poly ([1314, 609]:List M)))
      (r₀:=1791) (r₁:=122) (i:=395) (s₀:=456) (s₁:=1240)
      (α:=679) (β:=1169) (γ:=1770) (δ:=76) (c:=768) (k:=1211)
      ux_d30 vx_d30 ux_d31 vx_d31
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d61 : chartClass d61.exact=(61:ℕ) • p := by
    rw [add_d61,cc_d30,cc_d31]
    abel
  obtain ⟨d121,dg_d121,ux_d121,vx_d121,add_d121⟩ :=
    certified_secant d60 d61 (Or.inr dg_d60) dg_d61
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1]:List M))) (W:=(poly ([1410, 1704, 1744, 686]:List M))) (t:=(poly ([599, 1163]:List M)))
      (r₀:=453) (r₁:=41) (i:=345) (s₀:=36) (s₁:=686)
      (α:=82) (β:=1688) (γ:=1244) (δ:=1218) (c:=899) (k:=290)
      ux_d60 vx_d60 ux_d61 vx_d61
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d121 : chartClass d121.exact=(121:ℕ) • p := by
    rw [add_d121,cc_d60,cc_d61]
    abel
  obtain ⟨d241,dg_d241,ux_d241,vx_d241,add_d241⟩ :=
    certified_secant d120 d121 (Or.inr dg_d120) dg_d121
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1163]:List M))) (W:=(poly ([1383, 738, 1602, 914]:List M))) (t:=(poly ([247, 935]:List M)))
      (r₀:=1502) (r₁:=63) (i:=1614) (s₀:=573) (s₁:=914)
      (α:=71) (β:=0) (γ:=1419) (δ:=1290) (c:=352) (k:=457)
      ux_d120 vx_d120 ux_d121 vx_d121
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d241 : chartClass d241.exact=(241:ℕ) • p := by
    rw [add_d241,cc_d120,cc_d121]
    abel
  obtain ⟨d8Branch,dg_d8Branch,ux_d8Branch,vx_d8Branch,add_d8Branch⟩ :=
    certified_secant d4 d4Branch (Or.inr dg_d4) dg_d4Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1458]:List M))) (W:=(poly ([1684, 1504, 1545, 1036]:List M))) (t:=(poly ([510, 813]:List M)))
      (r₀:=221) (r₁:=1832) (i:=1447) (s₀:=91) (s₁:=1036)
      (α:=429) (β:=632) (γ:=1406) (δ:=435) (c:=973) (k:=610)
      ux_d4 vx_d4 ux_d4Branch vx_d4Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d8Branch : chartClass d8Branch.exact=(8:ℕ) • p+w := by
    rw [add_d8Branch,cc_d4,cc_d4Branch]
    abel
  obtain ⟨d16Branch,dg_d16Branch,ux_d16Branch,vx_d16Branch,add_d16Branch⟩ :=
    certified_secant d8 d8Branch (Or.inr dg_d8) dg_d8Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1005]:List M))) (W:=(poly ([1375, 1357, 1733, 438]:List M))) (t:=(poly ([1092, 1411]:List M)))
      (r₀:=1286) (r₁:=1504) (i:=955) (s₀:=1759) (s₁:=438)
      (α:=1152) (β:=36) (γ:=1659) (δ:=1657) (c:=452) (k:=45)
      ux_d8 vx_d8 ux_d8Branch vx_d8Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d16Branch : chartClass d16Branch.exact=(16:ℕ) • p+w := by
    rw [add_d16Branch,cc_d8,cc_d8Branch]
    abel
  obtain ⟨d31Branch,dg_d31Branch,ux_d31Branch,vx_d31Branch,add_d31Branch⟩ :=
    certified_secant d15 d16Branch (Or.inr dg_d15) dg_d16Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([722]:List M))) (W:=(poly ([880, 835, 1123, 1288]:List M))) (t:=(poly ([1154, 561]:List M)))
      (r₀:=129) (r₁:=1734) (i:=859) (s₀:=1180) (s₁:=1288)
      (α:=1184) (β:=431) (γ:=1044) (δ:=588) (c:=1458) (k:=1064)
      ux_d15 vx_d15 ux_d16Branch vx_d16Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d31Branch : chartClass d31Branch.exact=(31:ℕ) • p+w := by
    rw [add_d31Branch,cc_d15,cc_d16Branch]
    abel
  obtain ⟨d61Branch,dg_d61Branch,ux_d61Branch,vx_d61Branch,add_d61Branch⟩ :=
    certified_secant d30 d31Branch (Or.inr dg_d30) dg_d31Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([124]:List M))) (W:=(poly ([120, 733, 6, 708]:List M))) (t:=(poly ([1639, 1141]:List M)))
      (r₀:=1155) (r₁:=1169) (i:=1489) (s₀:=643) (s₁:=708)
      (α:=912) (β:=1598) (γ:=953) (δ:=573) (c:=1664) (k:=1839)
      ux_d30 vx_d30 ux_d31Branch vx_d31Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d61Branch : chartClass d61Branch.exact=(61:ℕ) • p+w := by
    rw [add_d61Branch,cc_d30,cc_d31Branch]
    abel
  obtain ⟨d121Branch,dg_d121Branch,ux_d121Branch,vx_d121Branch,add_d121Branch⟩ :=
    certified_secant d60 d61Branch (Or.inr dg_d60) dg_d61Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([875]:List M))) (W:=(poly ([1516, 36, 460, 1471]:List M))) (t:=(poly ([1392, 378]:List M)))
      (r₀:=220) (r₁:=1461) (i:=1037) (s₀:=1137) (s₁:=1471)
      (α:=246) (β:=631) (γ:=1815) (δ:=1198) (c:=1338) (k:=1574)
      ux_d60 vx_d60 ux_d61Branch vx_d61Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d121Branch : chartClass d121Branch.exact=(121:ℕ) • p+w := by
    rw [add_d121Branch,cc_d60,cc_d61Branch]
    abel
  obtain ⟨d242Branch,dg_d242Branch,ux_d242Branch,vx_d242Branch,add_d242Branch⟩ :=
    certified_secant d121 d121Branch (Or.inr dg_d121) dg_d121Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1030]:List M))) (W:=(poly ([1428, 1329, 1579, 179]:List M))) (t:=(poly ([1155, 1670]:List M)))
      (r₀:=1685) (r₁:=1057) (i:=1661) (s₀:=814) (s₁:=179)
      (α:=824) (β:=1699) (γ:=936) (δ:=1389) (c:=1241) (k:=222)
      ux_d121 vx_d121 ux_d121Branch vx_d121Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d242Branch : chartClass d242Branch.exact=(242:ℕ) • p+w := by
    rw [add_d242Branch,cc_d121,cc_d121Branch]
    abel
  obtain ⟨d483Branch,dg_d483Branch,ux_d483Branch,vx_d483Branch,add_d483Branch⟩ :=
    certified_secant d241 d242Branch (Or.inr dg_d241) dg_d242Branch
      (q₀:=(poly ([1]:List M))) (q₁:=(poly ([1540]:List M))) (W:=(poly ([731, 952, 1032, 464]:List M))) (t:=(poly ([1428, 1385]:List M)))
      (r₀:=1096) (r₁:=150) (i:=356) (s₀:=1032) (s₁:=464)
      (α:=0) (β:=85) (γ:=1118) (δ:=1551) (c:=1037) (k:=1660)
      ux_d241 vx_d241 ux_d242Branch vx_d242Branch
      (by cantor_poly) (by decide +kernel) (by cantor_poly)
      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)
  have cc_d483Branch : chartClass d483Branch.exact=(483:ℕ) • p+w := by
    rw [add_d483Branch,cc_d241,cc_d242Branch]
    abel
  exact ⟨d483Branch,dg_d483Branch,ux_d483Branch,vx_d483Branch,cc_d483Branch⟩

#print axioms exact_anchor_chart

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor
