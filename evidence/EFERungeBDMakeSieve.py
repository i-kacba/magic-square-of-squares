"""Emit exhaustive, kernel-verifiable factor certificates for the Runge values."""
from itertools import product
from sympy import factorint
from EFERungeBDExplicit import explicit
from EFERungeBDMakeTable import test_p,test_r
from EFERungeBDLucas import emit_lucas, emit_pow_lemmas


header='''import EFERungeBDTests
import EFERungeBDPrimeData

/-! Finite boundary sieve. The factor lists are verified by the kernel. -/
namespace ThreePrimeResidual.EFERungeBD
open FullPrime EFEFullPrime

def valueMass (d s t v : Bool) : ℕ :=
  mass (functionTerms d (signed s 1) (signed t 1) (signed v 1))

def valueAtOne (d s t v : Bool) : ℤ :=
  2*((half d (signed s 1) (signed t 1) (signed v 1)).map fun m => m.2.2).sum

def testValue (d s t v : Bool) (j : Fin 49) : ℤ :=
  valueAtOne d s t v + 64*((j.val : ℤ)-24)

def certificate (d s t v : Bool) (j : Fin 49) : Bool × List ℕ :=
  match d,s,t,v with
'''

tail='''

def certified (d s t v : Bool) (j : Fin 49) : Prop :=
  let (useR,L) := certificate d s t v j
  let w := testValue d s t v j
  let n := if useR then rTest d s t v w else pTest d s t v w
  w.natAbs ≤ valueMass d s t v →
    L.prod = n.natAbs ∧ (∀ q ∈ L, q ∈ knownPrimes) ∧ (∀ q ∈ L, q%4=1 → L.count q ≤ 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem all_certified (d s t v : Bool) (j : Fin 49) : certified d s t v j := by
  unfold certified
  cases d <;> cases s <;> cases t <;> cases v <;> revert j <;> decide +kernel

theorem value_at_one_bound (d s t v : Bool) : (valueAtOne d s t v).natAbs ≤ 738 := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

theorem no_boundary_pair (d s t v : Bool) {w : ℤ} {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pm : p%4=1) (rm : r%4=1)
    (m : w.natAbs ≤ valueMass d s t v) (c : (64:ℤ) ∣ w-valueAtOne d s t v)
    (P : (p:ℤ)^2 ∣ pTest d s t v w) (R : (r:ℤ)^2 ∣ rTest d s t v w) : False := by
  obtain ⟨k,hk⟩ := c
  have bm : w.natAbs ≤ 738 := m.trans (by
    cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel)
  have bc := value_at_one_bound d s t v
  have kw : -24 ≤ k ∧ k ≤ 24 := by omega
  let j : Fin 49 := ⟨(k+24).toNat, by omega⟩
  have e : testValue d s t v j = w := by
    unfold testValue
    dsimp [j]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ k+24)]
    omega
  have C := all_certified d s t v j
  unfold certified at C
  rw [e] at C
  cases h : certificate d s t v j with
  | mk isR L =>
      simp only [h] at C
      cases isR
      · exact reject_square hp pm L (C m).1 (fun q hq => known_prime q ((C m).2.1 q hq)) (C m).2.2 P
      · exact reject_square hr rm L (C m).1 (fun q hq => known_prime q ((C m).2.1 q hq)) (C m).2.2 R

#print axioms no_boundary_pair

end ThreePrimeResidual.EFERungeBD
'''


if __name__ == '__main__':
    import sys
    produce_table='--primes' not in sys.argv
    if produce_table:
        print(header,end='')
    known=set()
    for d,s,t,v in product((False,True),(1,-1),(1,-1),(1,-1)):
        _,H,_,_=explicit(d,s,t,v)
        mass=sum(abs(c) for c in H.values())
        center=sum(H.values())
        signs=[d,s==-1,t==-1,v==-1]
        if produce_table:
            print('  | '+','.join(str(b).lower() for b in signs)+' => match j.val with')
        for j in range(49):
            w=center+64*(j-24)
            if abs(w)>mass:
                continue
            nt=test_p(d,s,t,v,w)
            assert nt
            factors=factorint(abs(nt))
            use_r=any(p%4==1 and k>=2 for p,k in factors.items())
            if use_r:
                nt=test_r(d,s,t,v,w)
                assert nt
                factors=factorint(abs(nt))
            assert all(p%4!=1 or k<2 for p,k in factors.items())
            known.update(map(int,factors))
            entries=[int(p) for p,k in factors.items() for _ in range(k)]
            if produce_table:
                print(f'    | {j} => ({str(use_r).lower()}, {entries})')
        if produce_table:
            print('    | _ => (false, [])')
    if produce_table:
        print(tail)
        sys.exit()
    print('import EFERungeBDPrimeFactors\nimport Mathlib.NumberTheory.LucasPrimality\n\nnamespace ThreePrimeResidual.EFERungeBD\n')
    known=sorted(known)
    emit_pow_lemmas()
    print(f'\ndef knownPrimes : List ℕ := {known}\n')
    for p in known:
        if p>2**25:
            emit_lucas(p)
        else:
            print(f'set_option maxRecDepth 16384 in\nprivate theorem prime_{p} : Nat.Prime {p} := by norm_num')
    print('\ntheorem known_prime (q : ℕ) (h : q ∈ knownPrimes) : q.Prime := by')
    print('  simp only [knownPrimes,List.mem_cons,List.not_mem_nil,or_false] at h')
    print('  rcases h with '+' | '.join('rfl' for _ in known))
    for p in known:
        print(f'  · exact prime_{p}')
    print('\nend ThreePrimeResidual.EFERungeBD')
