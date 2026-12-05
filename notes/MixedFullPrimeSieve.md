# Full-prime sieve for the positive mixed branch

For the same positive `PairData` witness, let `r=n/d` be reduced. At an odd prime dividing the center and avoiding the two corners and the doubled edge, the projection resultant gives `p∤d` and `p⁴∣K(n,d)L(n,d)`. Write `ρ=n/d` in the residue field and set

- `K(ρ)=8ρ³+12ρ²−8ρ−13`.
- `L(ρ)=16ρ³+12ρ²−16ρ−13`.
- `f(ρ)=4ρ⁴−12ρ³−15ρ²+12ρ+12`.

`physical_full_prime_filter` uses the actual words for the high corner and edge. It requires `K(ρ)=0` or `L(ρ)=0`, and the three values `f(ρ)`, `2(1+ρ)`, and `2(1−ρ)` must all be squares in the residue field, with zero allowed.

Over ℚ put `u=t/(1+r)`. The rational half-angle gives a square `1+u²`. The two expressions to be reduced are `2(1+r)=(1+r)²(1+u²)` and `2(1−r)=t²(1+u²)`. Their reductions use only `n,d`. For any rational square written with a denominator prime to `p`, the reduced square root also has denominator prime to `p`, as follows by cross multiplication and coprimality. This is applied to the two displayed expressions and to `f(r)`. Also, both cubics take value −1 at `ρ=±1`. The identity `u²=(d−n)/(d+n)` consequently makes the reduced tangent denominator prime to `p` on any surviving branch.

## Sharp thresholds for this local sieve

For split primes the least passing prime is 13 for the left cubic and 17 for the right cubic. The kernel-checked low-prime tables are as follows.

| Prime | Passing residue | Cubic | Square roots for `f,+,−` |
| ---: | ---: | :---: | :--- |
| 5 | None | | |
| 13 | 7 | K | `0,4,1` |
| 17 | 14 | L | `8,8,5` |
| 29 | 16 | K | `11,11,12` |
| 37 | 16 | L | `11,16,9` |

The first two witnesses also work at fourth-power precision. At modulus `13⁴` the left witness is `ρ=3179` with square roots `702,7050,5357`. At modulus `17⁴` the right witness is `ρ=77449` with square roots `31084,3255,39792`.

An actual square grid with a prime avoiding all four offsets also satisfies the existing small-prime restrictions. Combining them gives `p≥29`. With this additional lower bound the right-cubic sieve begins at 37. The displayed witnesses certify the resultant and square tests at their stated precision.
