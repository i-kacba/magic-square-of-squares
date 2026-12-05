# Reciprocity test on the primitive progression cover

[computed] All eight type vectors are **COMPATIBLE** in every tested mode, including all quadratic coordinates combined with Gaussian quartic symbols.

Each entry gives sampled rank / (|A₂|, |A₃|, |A∞|) / zero-sum triples. The quartic column gives the pair (u,v) for W ≅ (Z/4)^u × (Z/2)^v in place of a single rank.

| Type | Q | Q + Q(i) | Q + Q(√2) | All quadratic | All quadratic + Gaussian quartic |
|---|---|---|---|---|---|
| 00000000 | 972 / 63,4,1 / 2 | 994 / 63,4,1 / 2 | 1048 / 63,4,1 / 2 | 1070 / 63,4,1 / 2 | (130,1002) / 232,4,1 / 2 |
| 00010111 | 972 / 64,4,1 / 2 | 994 / 64,4,1 / 2 | 1048 / 64,4,1 / 2 | 1070 / 64,4,1 / 2 | (130,1002) / 239,4,1 / 2 |
| 00100110 | 972 / 64,4,1 / 2 | 994 / 64,4,1 / 2 | 1048 / 64,4,1 / 2 | 1070 / 64,4,1 / 2 | (130,1002) / 232,4,1 / 2 |
| 00110001 | 972 / 63,4,1 / 2 | 994 / 63,4,1 / 2 | 1048 / 63,4,1 / 2 | 1070 / 63,4,1 / 2 | (130,1002) / 232,4,1 / 2 |
| 10000101 | 972 / 62,4,1 / 2 | 994 / 62,4,1 / 2 | 1048 / 62,4,1 / 2 | 1070 / 62,4,1 / 2 | (130,1002) / 234,4,1 / 2 |
| 10010010 | 972 / 64,4,1 / 2 | 994 / 64,4,1 / 2 | 1048 / 64,4,1 / 2 | 1070 / 64,4,1 / 2 | (130,1002) / 237,4,1 / 2 |
| 10100011 | 972 / 64,4,1 / 2 | 994 / 64,4,1 / 2 | 1048 / 64,4,1 / 2 | 1070 / 64,4,1 / 2 | (130,1002) / 234,4,1 / 2 |
| 10110100 | 972 / 64,4,1 / 2 | 994 / 64,4,1 / 2 | 1048 / 64,4,1 / 2 | 1070 / 64,4,1 / 2 | (130,1002) / 227,4,1 / 2 |

[computed] The quadratic table uses 203 odd primes up to 68633 and hit all 17 codimension-one forms and 66 codimension-two pairs. A separate 130-prime sample up to 743 already gave compatible triples for every type. The quartic table uses 76 odd primes up to 397 and includes Gaussian quartic coordinates with both arguments rational. Both prime sets cover all reduced classes modulo 48.

[proved] A witness sampled from each of A₂, A₃ and A∞ that sums to zero modulo a sampled W remains a witness modulo the full W. Ranks and quotient cardinalities describe the stated samples. The test produced no candidate obstruction law.

[computed] The five-cell cross and Bremner's seven-cell board satisfy the product formula exactly in all quadratic and Gaussian quartic coordinates. The controls also reproduced every actual large-prime vector in independently sampled spans for both the quadratic and combined quartic tests. Bremner's untargeted quadratic sample missed five primes. Independent scans of cell and collision strata recovered all five. The dyadic pairing also passed the Q₂ formula and norm-projection checks.

[computed] Reproduction commands, type transport and the line identities are in [METHODS.md](METHODS.md). The [quadratic output](table-large.log) and [quartic output](table-quartic.log) record the local witnesses. The control outputs are in [control.log](control.log) and [quartic-control.log](quartic-control.log).
