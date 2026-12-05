# Follow-up for the external mathematician

**Can you determine the noncolliding rational lifts for the fixed first triangle (161,240,289)?** The center of a prospective integer square can still grow without bound in this question. A proof excluding this fiber, a rational witness, or an arithmetic restriction that removes an infinite subfamily would advance the investigation. The numerical and local controls below explain the choice.

## What your common-class lemma settled

Write A=1−u−v, B=1−u+v, C=1+u−v, D=1+u+v. We verified your lemma in Lean 4.33.1 and connected it to the exact upstream declaration. Given the four square corners 1±u and 1±v, the three square products AB, CD and AC recover all four edges. The rational normalization after a single descent is also checked. In particular every prime of the residual twist divides both reduced numerators of v and √(1−u²), occurs to odd order in v and is 1 modulo 8. The general existence question remains open. [Upstream problem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/MagicSquares.lean)

We obtained a parametrization in both directions. Let x²+y²=z²+w²=1 and put u=xz, v=yw. Then AB=(x−z)², CD=(x+z)², AC=(y−w)² and BD=(y+w)². Conversely take l²=AB, r²=CD, h²=AC and j=lr/h. The two circle points are ((r+l)/2,(j−h)/2) and ((r−l)/2,(j+h)/2). This works throughout u,v>0, u+v<1. The four remaining corner tests plus pairwise distinctness of the positive offsets u,v,u+v,|u−v| suffice. Clearing the nine root denominators produces an integer solution.

## The proposed fiber

Fix (x,y)=(161/289,240/289). On the second circle choose z,w>0. Put t=z². Before testing individual corners, find rational z,w,r,s satisfying

```text
z² = t                  w² = 1−t
r² = 83521−25921t       s² = 25921+57600t
0 < t < 1               r,s > 0.
```

The two remaining square tests are 2(1+r/289) and 2(1+s/289). Indeed (r/289)²=1−u² and (s/289)²=1−v². For k²=1−u², k>0, a root L of 2(1+k) recovers the roots of 1±u as (1±u+k)/L. Conversely their sum or difference supplies L. Finally require u+v<1 and all four absolute offsets positive and distinct.

Two controls matter for this question.

- At (z,w)=(0,1) the four corners are 1,1,(7/17)²,(23/17)². The point lies on the collision locus. In every completion of ℚ, nearby points on the second circle keep the four corners nonzero and square. One can avoid the finitely many collision directions and choose the positive real chamber. Thus an obstruction based solely on absence of local points cannot remove this fiber.
- The four displayed linear factors in t give a degree-16 cover of the projective line, branched at their four distinct zeros and infinity. Each inertia group has order 2, so the smooth projective curve has genus 5. Its four triple-product elliptic quotients and one four-factor quotient have PARI rank intervals **[1,1], [2,2], [2,2], [1,1], [3,3]**. The first four ranks are in order of omitting z²,w²,r²,s² respectively. For comparison, the triangle (15,112,113) passes five positive-rank tests yet the four corners have no simultaneous solution modulo 23. The proposed triangle has the stronger local control above.

The rank computation can be reproduced in PARI/GP with the following code. Each original cubic has leading coefficient k. Scaling its abscissa by k and its ordinate by k converts it to the displayed monic form. For the four-factor product first substitute t=1/T and multiply by T⁴.

```gp
rank3(v) = {my(k=prod(i=1,3,v[i][1]),R=vector(3,i,-k*v[i][2]/v[i][1])); return(ellrank(ellinit([0,-sum(i=1,3,R[i]),0,R[1]*R[2]+R[1]*R[3]+R[2]*R[3],-prod(i=1,3,R[i])]))[1..2])};
a=161; b=240; H=289;
L=[[1,0],[-1,1],[-a^2,H^2],[b^2,a^2]];
for(i=1,4,print(rank3(vector(3,j,L[if(j<i,j,j+1)]))))
print(rank3([[1,-1],[H^2,-a^2],[a^2,b^2]]))
```

## A second route to the same question

Represent the second circle point by a primitive triple (c,d,K). For any primitive full grid the center root e satisfies HK=e². At a prime dividing HK, divisibility of either edge offset ac±bd is equivalent to divisibility of both hypotenuses H and K. All common primes must be 1 modulo 8. Here H=289=17², so K=n², e=17n. The two primitive triangles have their even legs in opposite positions: c is even and d is odd. This follows since both integer offsets 161c and 240d must be even. In fact 8 divides c, since center and corner roots are odd and their squares are 1 modulo 8.

Equivalently, one can seek primitive c,d>0 with c²+d²=n⁴ such that **289n²±161c and 289n²±240d** are four squares. Keep 161c+240d<289n² and impose the same distinctness condition on 161c,240d,161c+240d,|161c−240d|. Every such pair gives the full square by the three-product lemma.

If the full fiber resists classification, can you prove a bound or a strict arithmetic descent for n on this fiber, or exhibit a nonboundary rational point on the genus-five curve and evaluate both remaining square tests? Please include a checkable statement, its range, and the precise unproved step. The rational-point computation and the two final square tests can be reported separately.
