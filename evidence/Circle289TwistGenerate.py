"""Emit Lean residue tables for the four split cubics. Every coverage test is rechecked in Lean."""
from itertools import chain
from math import gcd, prod
import sys

def primes(v):
    return [p for p in (2,3,5,7,17,23) if v % p == 0]

def divisors(ps):
    return [1] if not ps else divisors(ps[1:]) + [ps[0]*i for i in divisors(ps[1:])]

def mask(N,k,offset):
    return sum(1 << v for v in {(offset+k*t*t)%N for t in range(N)})

def vector(values):
    return "["+", ".join(map(str,values))+"]"

def lookup(name, entries):
    print(f"private def {name} (k : ℕ) : ℕ :=")
    for k,v in entries:
        print(f"  if k={k} then {v} else")
    print("  0\n")

def main(D,part):
    name={-1:"Neg1",119:"119",161:"161",-391:"Neg391"}[D]
    ps=[primes(abs(v*D)) for v in (34,30,255)]
    K,J,L = map(divisors,ps)
    bad=sorted(set(chain(*ps)))
    powers={p:(6 if p==2 else 2) for p in bad}
    if part=="base":
        print("import Circle289TwistChart\n")
        print("/-! Prime supports for the upper-component descent classes. -/")
    elif part=="final":
        for p in bad:
            print(f"import Circle289Twist{name}P{p}")
        print("\n/-! Intersection of the local images for this twist. -/")
    else:
        print(f"import Circle289Twist{name}Support\n")
        print("/-! Square-residue masks on this prime-power chart, checked by kernel reduction. -/")
    print(f"namespace MagicSquareCircle289Twist.D{name}\n")
    if part=="base":
        for label,support,n in zip("KJL",ps,(18496,-14400,65025)):
            print(f"def {label} : List ℕ := products {vector(support)}")
            print(f"theorem mem{label} {{k : ℕ}} (h : Squarefree k) (v : k ∣ ({n}*({D}:ℤ)^2).natAbs) : k ∈ {label} := by")
            print(f"  apply mem_products (by decide +kernel : ∀ p ∈ {vector(support)}, Nat.Prime p)")
            print(f"  exact (h.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp (v.trans (by decide +kernel))\n")
    elif part=="final":
        cl={-1:(34,2,17),119:(119,119,1),161:(161,161,1),-391:(1,391,391)}[D]
        result=f"(k=1 ∧ j=1 ∧ l=1) ∨ (k={cl[0]} ∧ j={cl[1]} ∧ l={cl[2]})"
        print(f"theorem rows {{k j l : ℕ}} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)\n    (sq : IsSquare (k*j*l)) (r : IntegralRow ({D}) k j l) : {result} := by")
        print("  have tab : ∀ k ∈ K, ∀ j ∈ J, ∀ l ∈ L, IsSquare (k*j*l) →")
        for p in bad:
            print(f"      possible m{p} ({D}) k j l = true →")
        print(f"      {result} := by decide +kernel")
        print("  exact tab k hk j hj l hl sq"+"".join(f" (sieve{p} hk hj hl r)" for p in bad))
    else:
        p=int(part)
        e=powers[p]; N=p**e
        merged=sorted(set(K+J+L))
        for (f,cs,s) in [("plain",merged,0),("first",J,64*D),("second",L,289*D)]:
            lookup(f+str(p),[(k,mask(N,k,s)) for k in cs])
        inf=vector(sorted({x*x%N for x in range(0,N,p)}))
        print(f"def m{p} : Masks {N} := ⟨plain{p},first{p},second{p},{inf}⟩\n")
        print(f"theorem sieve{p} {{k j l : ℕ}} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)\n    (r : IntegralRow ({D}) k j l) : possible m{p} ({D}) k j l=true := by")
        for key,vals,attr,s in [("ck","K","plain",0),("cj","J","plain",0),("cl","L","plain",0),("ca","J","first",f"64*(({D}:ℤ):ZMod {N})"),("cb","L","second",f"289*(({D}:ℤ):ZMod {N})")]:
            print(f"  have {key} : ∀ k ∈ {vals}, Covers {N} ({s}) k (m{p}.{attr} k) := by\n    unfold Covers; decide +kernel")
        print(f"  apply chart_sieve (p:={p}) (e:={e}) (by decide) (by decide) m{p} r (ck k hk) (cj j hj) (cl l hl)")
        print("    (ca j hj) (cb l hl)")
        print("  decide +kernel")
    print(f"\nend MagicSquareCircle289Twist.D{name}")
if __name__=="__main__":
    main(int(sys.argv[1]),sys.argv[2])
