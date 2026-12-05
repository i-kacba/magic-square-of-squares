"""Additional common-parameter test for the nontrivial squareclass row."""
from Circle34225OtherLocal import charts, factors, divisors, complement

def main():
    squares_of = (43105,22015,2035,56424445)
    candidates = set(divisors([2,3,7,11,17,19,233]))
    for p,modulus in [(2,32),(3,9),(7,49),(11,121)]:
        squares = {i*i%modulus for i in range(modulus)}
        classes = set(squares_of) | candidates | {complement(2563,k) for k in candidates}
        mask = {k:{k*z%modulus for z in squares} for k in classes}
        found = set()
        for m,n in charts(p,modulus):
            if not all(v%modulus in mask[k] for v,k in zip(factors(m,n),squares_of)):
                continue
            plus = (11*m+8*n)*(19*m-3*n)%modulus
            minus = (11*m-8*n)*(19*m+3*n)%modulus
            found.update(k for k in candidates if plus in mask[k] and minus in mask[complement(2563,k)])
        candidates = found
        print(modulus,len(found),sorted(found) if len(found)<=4 else "")
    assert candidates == {2,5126}

if __name__=="__main__":
    main()
