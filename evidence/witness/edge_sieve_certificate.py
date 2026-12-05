from itertools import product
from pathlib import Path

from edge_sieve import factors, profiles


MODULI = (64, 9, 5, 169, 1369, 23)
PRIMES = (2, 3, 5, 13, 37, 23)
EXPONENTS = (6, 2, 1, 2, 2, 1)


def lean(x, arrays=False):
    if isinstance(x, int):
        return str(x)
    if isinstance(x, tuple):
        return '('+', '.join(map(lean,x))+')'
    return ('#' if arrays else '') + '['+', '.join(map(lean,x))+']'


def tree(values, start=0):
    if all(x == values[0] for x in values):
        return f'(.leaf {lean(values[0])})'
    split = len(values)//2
    pivot = start + split
    return f'(.node {pivot} {tree(values[:split], start)} {tree(values[split:], pivot)})'


def bank_for(m, p):
    unit_reps = [1,3,5,7] if p == 2 else [1, next(a for a in range(2,p) if pow(a,(p-1)//2,p) != 1)]
    reps = unit_reps + [p*a for a in unit_reps]
    roots, shapes, decode = ([[] for _ in range(m)], [[] for _ in range(m)], [None]*m)
    for x in range(m):
        roots[x*x % m].append(x)
    for code, rep in enumerate(reps):
        for x in range(m):
            z = rep*x*x % m
            if code not in shapes[z]:
                shapes[z].append(code)
            if decode[z] is None:
                decode[z] = (code,x)
    if m == p:
        decode[0] = (len(unit_reps), 1)
    assert all(r is not None for r in decode)
    bank = 0
    for t in range(m):
        for h, n in ((t,1),(1,t)):
            qs = (h*h-247401*n*n,(h+51*n)**2+244800*n*n,(h+4851*n)**2-23284800*n*n)
            ys = roots[n*h*(h+51*n)*(h+4851*n) % m]
            if not any(all(roots[u % m] for u in (y*(50*y+qs[0]),2*y*(52*y+qs[1]),2*y*(148*y+qs[2]))) for y in ys):
                continue
            for d in unit_reps:
                choices = [shapes[d*z % m] for z in factors(h,n)]
                for a,b,c,e in product(*choices):
                    bank |= 1 << (a+8*b+64*c+512*e)
    return reps, len(unit_reps), roots, shapes, decode, bank


def main():
    survivors = profiles()
    for modulus, p, exponent in zip(MODULI,PRIMES,EXPONENTS):
        reps, units, roots, shapes, decode, bank = bank_for(modulus,p)
        def admits(d):
            a,b,c,e = (decode[z%modulus][0] for z in d)
            return bank >> (a+8*b+64*c+512*e) & 1
        survivors = {d for d in survivors if admits(d)}
        print(f'MODULAR modulus={modulus} bank_entries={bank.bit_count()} remaining={len(survivors)}', flush=True)
        out = Path(f'WitnessEdgeSieveData{modulus}.lean')
        out.write_text(f'''import WitnessEdgeSieveLocal

namespace MagicSquares.Witness.EdgeSieve

set_option maxRecDepth 12000 in
{'noncomputable ' if modulus == 1369 else ''}def table{modulus} : LocalTable where
  modulus := {modulus}
  reps := {lean(reps, True)}
  unitCount := {units}
  roots := {tree(roots)}
  shapes := {tree(shapes)}
  decode := {tree(decode)}
  bank := {bank}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem verify{modulus} : Verified table{modulus} := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem necessary{modulus} {{d k : Tuple}} {{m y : ℤ}} {{n : ℕ}}
    (hc : m.natAbs.Coprime n) (hf : ∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m (n : ℤ) y) : keeps table{modulus} d = true :=
  local_necessary table{modulus} verify{modulus} (p := {p}) (e := {exponent})
    (by decide) (by decide) rfl hc hf hr

#print axioms necessary{modulus}

end MagicSquares.Witness.EdgeSieve
''')
    print(f'RETAIN {sorted(survivors)}')
    assert len(survivors) == 4


if __name__ == '__main__':
    main()
