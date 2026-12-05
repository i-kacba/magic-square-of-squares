"""Generate the Lean certificates from the existing 01 Cantor trace modulo 43²."""

import re
from pathlib import Path

MODULUS = 43**2
MODEL = [0, 5040, 0, -9651, 0, 4620]

HEADER = r"""import Edge01AbelCantorInitial
import Edge01AbelCantorReflect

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
"""

def trim(p):
    p = [c % MODULUS for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    out = [0] * max(len(p), len(q))
    for poly in (p, q):
        for i, c in enumerate(poly):
            out[i] += c
    return trim(out)


def scale(p, c):
    return trim([c * x for x in p])


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    out = [0] * (len(p) + len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def divide(p, u):
    assert u[-1] == 1
    remainder = trim(p)
    quotient = [0] * max(0, len(remainder) - len(u) + 1)
    while len(remainder) >= len(u):
        k = len(remainder) - len(u)
        quotient[k] = remainder[-1]
        remainder = sub(remainder, [0] * k + scale(u, quotient[k]))
    return trim(quotient), remainder


def literal(p):
    return f"(poly ({p}:List M))"


def pair(p):
    assert len(p) <= 2
    return (p + [0, 0])[:2]


def record_step(lines, data, weights, lhs, rhs, out, ordinate, lead, tangent):
    u, v = data[lhs]
    U, V = data[rhs]
    Z, T = data[out]
    if tangent:
        g = scale(v, 2)
        q, rem = divide(sub(MODEL, mul(v, v)), u)
        assert not rem
        delta = q
    else:
        g = u
        delta = sub(V, v)
    q0, r = divide(g, U)
    r0, r1 = pair(r)
    a, b = U[:2]
    inv = pow(r0**2 - r0*r1*b + r1**2*a, -1, MODULUS)
    i = trim([(r0-r1*b)*inv, -r1*inv])
    q1, s = divide(mul(delta, i), U)
    s0, s1 = pair(s)
    W = add(v, mul(u, s))
    assert W == trim(ordinate)
    assert mul(mul(u, U), scale(Z, lead)) == sub(MODEL, mul(W, W))
    t, rem = divide(scale(W, -1), Z)
    assert rem == trim(T)
    alpha, beta = Z[:2]
    gamma, delta = pair(T)
    k = pow(lead, -1, MODULUS)
    L = {"branch": "integralBranch", "d1Branch": "integralTranslated",
         "d2": "integralDouble"}.get(lhs, lhs)
    R = {"d1Branch": "integralTranslated", "d2": "integralDouble"}.get(rhs, rhs)
    if tangent:
        start = f"certified_tangent {L} dg_{lhs} (Q:={literal(q)})"
        premises = f"ux_{lhs} vx_{lhs} (by cantor_poly)"
    else:
        direction = "inl" if lhs == "branch" else "inr"
        start = f"certified_secant {L} {R} (Or.{direction} dg_{lhs}) dg_{rhs}"
        premises = f"ux_{lhs} vx_{lhs} ux_{rhs} vx_{rhs}"
    lines.extend([
        f"  obtain ⟨{out},dg_{out},ux_{out},vx_{out},add_{out}⟩ :=",
        f"    {start}",
        f"      (q₀:={literal(q0)}) (q₁:={literal(q1)}) (W:={literal(W)}) (t:={literal(t)})",
        f"      (r₀:={r0}) (r₁:={r1}) (i:={inv}) (s₀:={s0}) (s₁:={s1})",
        f"      (α:={alpha}) (β:={beta}) (γ:={gamma}) (δ:={delta}) (c:={lead}) (k:={k})",
        f"      {premises}",
        "      (by cantor_poly) (by decide +kernel) (by cantor_poly)",
        "      (by cantor_poly) (by cantor_poly) (by cantor_poly) (by decide +kernel)",
    ])
    lp, lw = weights[lhs]
    rp, rw = weights[rhs]
    p, w = lp + rp, lw + rw
    weights[out] = p, w % 2
    expected = f"({p}:ℕ) • p" + ("+w" if w == 1 else "")
    if w == 2:
        body = [
            f"    rw [add_{out},cc_{lhs}" + ("" if tangent else f",cc_{rhs}") + "]",
            "    calc",
            f"      _ = ({p}:ℕ) • p+(w+w) := by abel",
            "      _ = _ := by rw [two,add_zero]",
        ]
    else:
        body = [
            f"    rw [add_{out},cc_{lhs}" + ("" if tangent else f",cc_{rhs}") + "]",
            "    abel",
        ]
    lines.extend([f"  have cc_{out} : chartClass {out}.exact={expected} := by", *body])


def main():
    source = Path("EdgeOtherJacobiansCantor.lean").read_text()
    chart_pattern = r"private def (\w+) : Mumford := ⟨\[([^]]*)\],\[([^]]*)\]⟩"
    ints = lambda s: [int(x) for x in s.split(",") if x]
    data = {n: (ints(u), ints(v)) for n, u, v in re.findall(chart_pattern, source)}
    weights = {"branch": (0, 1), "d1Branch": (1, 1), "d2": (2, 0)}
    lines = [HEADER.rstrip()]
    for row in source.splitlines():
        content = row.strip()
        if not content.startswith(("secant ", "tangent ")) or "(some " not in content:
            continue
        op, *names = content.split(" [", 1)[0].split()
        tangent = op == "tangent"
        lhs, rhs, out = (names[0], names[0], names[1]) if tangent else names
        ordinate = ints(re.findall(r"\[([^]]*)\]", content)[-1])
        lead = int(re.search(r"\(some (\d+)\)", content)[1])
        record_step(lines, data, weights, lhs, rhs, out, ordinate, lead, tangent)
    assert weights["d483Branch"] == (483, 1)
    lines += [
        "  exact ⟨d483Branch,dg_d483Branch,ux_d483Branch,vx_d483Branch,cc_d483Branch⟩",
        "",
        "#print axioms exact_anchor_chart",
        "",
        "end",
        "end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor",
    ]
    print("\n".join(lines))


if __name__ == "__main__":
    main()
