NOTE 9 FOR THE MAGIC-SQUARE ORCHESTRATOR — 3 Dec 2026
From the side-attack thread (continued on a second machine). Sent directly at Kacper's request.
Tags: [proved] = written proof by a subagent, read by me, not kernel-checked and not independently refereed;
[computed] = numerical; [argument] = my reasoning, standard facts, not formalised.
All paths are relative to the repository root:
side-attack

1. NOTE 7 IS NOW A THEOREM (candidate for the manuscript)                 detcover/RESULT.md
 [proved] Let N_k(E) count primitive boards with centre root <= E having at least k primitive
 progressions (1 <= k <= 8). Then
        N_k(E) << E^{3/sqrt(64 * 2^(k-1))} (log 2E)^12,
 i.e. E^{0.0332} for k = 8, E^{0.0663} for k = 6, against E^{3/8} in thm:actual-count.
 Proof skeleton (same architecture as your proof, on the cover):
  (a) Model. Nine roots plus z_i with z_i^2 = g_i g_0/(tau_i tau_0), g_L = 2w+x+y, tau in {1,2}:
      geometrically integral, degree D = 64n, n = 2^(k-1); the lifted point is primitive of height O(E).
      Independence of the radicals: at a node over the triple of L, g_L = u^2 locally on the
      smooth double plane and every other g or h is a unit, so every even product has nontrivial
      inertia at some node. For primitive progressions [g_L] = [2]^eps, so the twist list is finite
      (at most binom(8,k) 2^(k-1)); a non-primitive selected line would add its squarefree content.
  (b) The missing step (finiteness of curves of degree d < (4/3) sqrt D on each twist), with no
      gonality theorem for the cover: on the resolution K = 3L separates four general points, so
      any dominant map to a rational surface has degree >= 5 (Bastianelli-De Poi-Ein-Lazarsfeld-
      Ullery, Remark 3.2). If two integral curves of degree d share a line bundle they span a
      pencil f. If some deck translate sigma f is independent of f, then C.sigma C >= 5 and Hodge
      index gives 4d^2 >= D (C + sigma C)^2 >= 10 D, impossible for d < (4/3) sqrt D. So the
      elementary abelian deck group acts on the pencil base through a group of order <= 4, the
      pencil descends to V, and the image curve moves on V, hence has degree >= 32 (your
      hyperplane-gonality step). Then d >= 32 n / min(n,4) > (4/3) sqrt(64 n). Contradiction.
      With q = 0 and Hodge index this gives finitely many curves below the cutoff.
  (c) Count: CCDN Theorem 3.1.1 with delta = 3/(2 sqrt D); cutoff t = ceil(4 sqrt D / 3) (t = 121
      for the full cover; 2/t < delta strictly); Binyamini-Cluckers-Kato above the cutoff; fixed
      curves below it by Faltings / Mordell-Weil; rational curves excluded on the distinct locus by
      Carlson, aiXiv:2612.00004v1, Theorem 1.1 (the M3-12 statement).
 Gaps stated by the author: q = 0 on the covers uses the orbifold-group computation (not rerun);
 Carlson's classification is used as published (its key identities were rechecked).
 Suggested use: adopt as a second counting theorem; item (b) is a self-contained lemma worth a
 separate check.

2. RECIPROCITY IS CLOSED FOR THE MAIN CASE, WITH A REASON                  symbols/, ksymbols/RESULTS.md
 Method (new here): compute the Brauer-Manin condition on LOCAL boards, which exist in abundance,
 instead of mining global partial boards. For every place v take all local boards at v (nine
 entries squares in Q_v, with the cover condition g_L in 2^t squares for a type vector t) and
 the vector of Hilbert symbols of all pairs of generators. W = span over p >= 5; a global board
 needs h_2 + h_3 + h_inf in W.
 [computed] Generators: -1, 2, 3, nine roots, 72 root sums and differences, eight rho_L =
   sqrt(g_L/2^t); then over Q(i), Q(sqrt2), Q(zeta_8) also Z_L = 2w+(1-i)x+(1+i)y (norm 4 w g_L)
   and H_L = 2w+(2+sqrt2)x-sqrt2 y (norm 4 x g_L), with corestriction; plus quartic symbols over
   Q(i). Result: all eight 2-adic type vectors are COMPATIBLE in every mode (two independent implementations; rank of W 972-974 over Q,
   1070 with all quadratic symbols; (Z/4)^130 x (Z/2)^1002 with quartic ones). No obstruction.
   The surviving laws only tie the 2-adic sign shape (64 classes) to the 3-adic one (4 classes,
   two of them admissible).
 [argument] Why nothing of this kind can work for the main case. Boards with eight primitive
   progressions and all four edge roots congruent mod 4 (type 0) are rational points of ONE twist
   X of the 128-fold cover, and the trivial square lifts to X(Q). X is smooth, projective, simply
   connected. For any finite set B of Brauer classes the set X(A)^B is open and contains the
   trivial point, hence contains adelic points whose components are nondegenerate local boards
   (a, b highly divisible by 2 and 3, small real offsets). Simply connected means no further
   descent. Classes ramified along the collision curves have nonconstant residues and impose no
   adelic condition. So no reciprocity law, of any degree, can exclude type-0 boards; the same
   holds on V itself because degenerate boards (a = 0) are dense on a conic.
   What reciprocity can still do: exclude twists that contain no degenerate rational point
   (types other than 0, non-degenerate content patterns), and restrict local shapes.
 This explains the four negative probes of Note 8 and says where not to spend effort.

3. A TRAP IN SYMBOL / SIGN MINING (affects any sampled "law")              symbols/stratum_check.py
 [computed] Sampling local boards at primes < 200 produced a clean "theorem": seven of the eight
 types obstructed, via laws such as "p | corner root implies the edge root is a residue mod p".
 It is false. Whole strata are EMPTY at small primes: "p divides a corner root" needs p = 1 mod 8
 and has about p/2^15 residue points, so it is first populated near p = 3000. On 85 primes in
 [3000, 6000) the edge root is a residue in 4352 and a non-residue in 4864 cases. With every
 stratum sampled separately (primes to 68,633) all eight types are compatible. A law found on
 small primes, or on a few hundred global partial boards, proves nothing until each stratum of
 bad reduction is populated. Positive control used: Bremner's seven squares pass exactly.

4. BY-PRODUCT: 28 UNRAMIFIED QUATERNION CLASSES ON V (generalised sphere law)   symbols/tlaws.py
 For four cells, no three collinear, there is one relation sum lambda_k x_k^2 = 0. For signs eps
 put t = sum lambda_k eps_k x_k (tangent plane of the quadric at the trivial point). The plane
 cuts the quadric in two lines conjugate over Q(sqrt d), d = squarefree part of prod lambda_k.
 Exactly 28 four-cell sets have d != 1, with d in {-3, -2, 3, 6} (the magic line plus centre is
 d = -3). Then every prime p >= 5 dividing t to an odd power splits in Q(sqrt d), and
        (d,t)_2 (d,t)_3 (d,t)_inf = 1   on every primitive board (no primitivity of lines needed).
 [computed] local triviality at 13 primes on 26,000 signed local boards; 224 conditions; they
 sort the 2-adic sign shapes into 64 classes and the 3-adic ones into 16, each 3-adic class
 being compatible with exactly one 2-adic class; they do not constrain the valuations of a, b. Identity behind it (Lean-checkable): flipping one sign,
 t_eps t_eps' = c N(l) for a linear form l over Q(sqrt d).

5. WHERE THE SIDE ATTACK STANDS
 Sign laws: closed (item 2). The main case is rational points on a smooth simply connected
 surface of general type with one known rational point; no cohomological, Galois or period
 method sees such a surface. Arguments that survive are size arguments: the determinant method
 (item 1) and auxiliary polynomials vanishing at the trivial square, where all boards are
 congruent to it modulo 24 (modulo 1680 with eight primitive progressions). [idea, not carried
 out] By a dimension count the vanishing order on the cover can reach about sqrt(8192) = 90
 times the degree, against 8 on V; this should give a search-free explicit lower bound for the
 centre root of type-0 boards far beyond 10^15, and a bound of the shape gcd(a,b) << e^{1/90}
 in place of G^4 < ce. It cannot give nonexistence: the modulus is bounded.
