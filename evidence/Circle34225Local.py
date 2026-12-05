"""Joint projective residue charts for the signed 34225 covers."""


def factors(m, n):
    return [((a*m)**2 - (b*n)**2) for a, b in ((13, 4), (4, 13), (17, 9), (9, 17))]


def charts(p, modulus):
    yield from ((t, 1) for t in range(modulus))
    yield from ((1, t) for t in range(0, modulus, p))


def main():
    magnitudes = (1, 7, 185, 257, 1295, 1799, 47545, 332815)
    survivors = {sign*d for d in magnitudes for sign in (-1, 1)}
    for p, modulus in ((5, 625), (13, 13)):
        squares = {i*i % modulus for i in range(modulus)}
        found = set()
        for m, n in charts(p, modulus):
            a, b, c, f = factors(m, n)
            found.update(d for d in survivors if d*a*b % modulus in squares and d*c*f % modulus in squares)
        print(modulus, "eliminates", sorted(survivors - found), "leaves", sorted(found))
        survivors = found
    assert survivors == {-257, -1, 1, 257}


if __name__ == "__main__":
    main()
