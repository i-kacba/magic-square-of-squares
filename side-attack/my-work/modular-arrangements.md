# Cuboid and ball-quotient calculations

## Cuboid and descent

[proved] Set `X=m`, `Y=a`, `Z=-(m+a-b)/2`. This linear transformation has determinant `1/2`. The other four cuboid coordinates `X+Y,X+Z,Y+Z,X+Y+Z` are `m+a,(m-a+b)/2,-(m-a-b)/2,(m+a+b)/2`. The square classes in the order `X,Y,Z,X+Y,X+Z,Y+Z,X+Y+Z` are `1,d,-2,1,2,-2,2`, where `d=[a]`. The other three one-collision arrangements are obtained with `a` replaced by `-a,b,-b` and the complementary coordinate chosen accordingly.

[literature] Over `Q(i)` the cuboid is `(X(8) × X(8))/diag Γ(4)/Γ(8)` with the order-eight diagonal group, or the compactification for `Δ(4,8)={(M,N)∈Γ(4)² : M=N mod 8}`. The noncuspidal moduli problem consists of a full symplectic level-4 marking on the first elliptic curve and a Weil-pairing-preserving isomorphism of their 8-torsion group schemes. Its restriction transports the marking to the second curve. Of the 96 zero-dimensional cusps, 48 have diagonal stabilizer acting as `(-1,-1)` on the two local parameters, giving the ordinary double points of the cuboid. [Freitag–Salvati Manni, Thms. 2.4, 6.3 and Prop. 2.5](https://arxiv.org/abs/1303.6495); [Stoll–Testa, §4](https://arxiv.org/abs/1009.0388).

[proved] Use Freitag–Salvati Manni's coordinate order `W1²=X`, `W2²=Y`, `W3²=Z`. Write `r±=√(m+a±b)`, `c=r+/√2`, `w=i r-/√2`, `D=c+w`, `F=Q(i,√2,√a)`. Inverting their theta formulas gives

```
t = (e-i√a)/D, s = (e+i√a)/D, ts=(c-w)/D.
```

Indeed `t=θ10(2z)/θ00(2z)` and `s=θ10(2z')/θ00(2z')`, and the modular lambda is `λ(t)=4t²/(1+t²)²`. Neither factor is cuspidal since `t,s,1±t²,1±s²` are nonzero. Put `A±=e r+ ∓√a r-` and `B±=e r- ±√a r+`. Substituting for `t±1/t` gives conjugate Legendre curves over `L=Q(√a)`:

```
E±: y²=x(x-1)(x-λ±),
λ±=2(m+a)²/A±²,  1-λ±=-B±²/A±².
```

They have full `4`-torsion over `F`: all root differences are squares there. They are the modular curves' elliptic fibers over `F`, including at special j, since a geometric isomorphism between two elliptic curves with full rational 4-torsion descends. Its Galois cocycle fixes all 4-torsion and such an automorphism is trivial. On the cuboid, fixing `Q(i,√2)` and changing the sign of `√a` changes `W2` alone, which exchanges the modular factors and inverts the 8-congruence. No choice of signs for the remaining roots changes this conclusion.

[proved] The markings lift to `X(8)` by adjoining square roots of `2t,1-t²,1+t²` and their counterparts for `s`. In this order their pairwise products are `4(m+a)/D²`, `-2(m-a-b)/D²`, `2(m-a+b)/D²`. This verifies the equality of Kummer classes over `F` and describes the common 8-division field explicitly. Since the Weil pairing already implies that both division fields over `L` contain `F=L(ζ₈)`, they are equal over `L` and the common field is Galois over Q. The symplectic isomorphism asserted here is over `F`.

[proved] The four cuboid projections use all nine entry forms between them, so requiring all four compatible lifts on the same base point reproduces those nine square conditions. Each fixed pair `d_a,d_b` of nonzero rational square classes has simultaneous nonsingular local witnesses at every place, by taking `m=1,a=d_a u²,b=d_b v²` with sufficiently small nonzero local `u,v` and avoiding the finitely many collision lines. Thus separate local solubility cannot eliminate a fixed pair. The geometric family still dominates `X(4)²`, so no fixed isogeny polynomial relates either pair identically on the full square-root surface.

[literature] General symplectic 8-congruence does not imply isogeny even over Q, and the cuboid itself still has no known nondegenerate Q-point. Real-quadratic modularity applies to the positive-offset pair over `L`, but full rational 2-torsion makes the residual mod-2 representation trivial. There is no bounded prime support in the conductor from the modular formula alone. [Fisher, Cor. 1.3](https://doi.org/10.1007/s00209-019-02392-9); [Freitas–Le Hung–Siksek](https://arxiv.org/abs/1310.7088); [Stoll–Testa](https://arxiv.org/abs/1009.0388); [Horie–Yamauchi](https://arxiv.org/abs/2512.22520).

## Ball quotient

[proved] In coordinates `U,V,W`, the nine reflecting lines are the axes and equalities up to sign. The map `[U:V:W] → [U²:V²:W²]` is an orbifold cover of degree 4 to the plane with axis order 4 and equality-line order 2, away from the three coordinate vertices, which are cusps. This target is the pure ordered Deligne–Mostow orbifold with weights `(1,1,1,2,3)/4`: normalize the marks of weights `2/4,3/4` to `0,∞`; the three marks of weight `1/4` give `[t1:t2:t3]`. The collision orders are 4 at `ti=0` and 2 at `ti=tj`. The three equal-weight partitions of total weight 1 on each side give the three coordinate vertices. The exact subgroup for `B3` is the kernel of the two monodromy characters of `√(t2/t1),√(t3/t1)` in this pure lattice. By the arithmeticity criterion the ambient unitary lattice is Gaussian, as the cyclotomic field is `Q(i)` with only one conjugate pair of embeddings. [Deligne–Mostow, §§3, 10–12](https://www.numdam.org/item/PMIHES_1986__63__5_0/).

[proved] The period construction uses the primitive fourth-root eigenspaces of the genus-four cyclic cover `y⁴=x²∏(x-ti)`. Equivalently it uses the polarized Prym of the double cover of `z²=∏(x-ti)` given by `z=y²/x`. The threefold has a Gaussian action of signature `(2,1)` up to interchange of the embeddings. In the arrangement with seven entry lines and two collision lines, take `(U,V,W)=(m+a,m-a,b)`. For a point on the `d_a,d_b` twist of the full square-root cover, lift the above period configuration with the Kummer coordinates `z_ℓ²=ℓ/(δ_ℓ m)`, with `δ_a=d_a`, `δ_b=d_b`, and all other `δ_ℓ=1`. This gives the covering level as monodromy data and leaves the underlying Prym construction intact. The original `B3` in `(m,a,b)` also branches on the collision lines `a±b`, so specifying all its square classes requires two additional parameters.

[computed] Exact incidence enumeration gives `(t2,t3,t4)=(3,6,0),(6,4,3),(12,8,0)` and `(c1²,c2)=(1/4,1/8),(9/4,3/4),(9/4,3/2)` for cuboid, `B3`, and the nine entries. There are no proportional entry subsets with more than six lines. Small log Fano subsets do exhibit proportionality. See `verify_modular_arrangements.py`.
