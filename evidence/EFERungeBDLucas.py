"""Emit a Lucas primality proof with binary modular exponent certificates."""
from sympy import factorint, primitive_root


def emit_pow_lemmas():
    print('''private theorem pow_even {R : Type*} [Monoid R] {a b c : R} {n k : ℕ}
    (hn : n = k*2) (hk : a^k=b) (h : b^2=c) : a^n=c := by
  rw [hn,pow_mul,hk,h]

private theorem pow_odd {R : Type*} [Monoid R] {a b c : R} {n k : ℕ}
    (hn : n = k*2+1) (hk : a^k=b) (h : b^2*a=c) : a^n=c := by
  rw [hn,pow_add,pow_mul,hk,pow_one,h]
''')


def power_check(p, a, e, name):
    k=1
    previous=f'{name}_1'
    base=f'({a}:ZMod {p})'
    print(f'  have {previous} : {base}^1 = {a%p} := by decide +kernel')
    for bit in map(int, bin(e)[3:]):
        n=2*k+bit
        step=f'{name}_{n}'
        theorem='pow_odd' if bit else 'pow_even'
        print(f'''  have {step} : {base}^{n} = {pow(a,n,p)} :=
    {theorem} (a:={base}) (b:={pow(a,k,p)}) (c:={pow(a,n,p)}) (n:={n}) (k:={k})
      (by decide) {previous} (by decide +kernel)''')
        k,previous=n,step
    return previous


def emit_lucas(p):
    a=int(primitive_root(p))
    base=f'({a}:ZMod {p})'
    prime_powers=factorint(p-1)
    factors=[int(q) for q,e in prime_powers.items() for _ in range(e)]
    print('set_option maxHeartbeats 800000 in')
    print(f'private theorem prime_{p} : Nat.Prime {p} := by')
    one=power_check(p,a,p-1,'full_pow')
    assert pow(a,p-1,p)==1
    for q in prime_powers:
        e=(p-1)//int(q)
        step=power_check(p,a,e,f'power_{q}')
        assert pow(a,e,p)!=1
        print(f'  have not_{q} : {base}^{e} ≠ 1 := by rw [{step}]; decide +kernel')
    print(f'  have original : {base}^({p}-1 : ℕ) = 1 :=')
    print(f'    (congrArg (fun j : ℕ => {base}^j) (show ({p}:ℕ)-1 = {p-1} by decide)).trans {one}')
    print(f'  refine lucas_primality {p} {base} original ?_')
    print(f'  have pf : ∀ q ∈ ({factors}:List ℕ), Nat.Prime q := by')
    print('    intro q h')
    print('    simp only [List.mem_cons,List.not_mem_nil,or_false] at h')
    print('    rcases h with '+ ' | '.join('rfl' for _ in factors) + ' <;> norm_num')
    print('  intro q hq hdiv')
    print(f'  have hm := mem_of_prime_dvd_product hq {factors} pf (by exact hdiv)')
    print('  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm')
    print('  rcases hm with '+ ' | '.join('rfl' for _ in factors))
    for q in factors:
        e=(p-1)//q
        print(f'  · intro H')
        print(f'    exact not_{q} ((congrArg (fun j : ℕ => {base}^j)')
        print(f'      (show (({p}-1)/{q}:ℕ) = {e} by decide)).symm.trans H)')
