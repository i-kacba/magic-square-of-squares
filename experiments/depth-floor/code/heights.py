# Canonical height on y^2 = x^3 - D^2 x in the normalisation of THEOREM.md (h ~ h(x)/2), from the abscissa
# alone. For R with rational X = x/D, put R2 = 2R: X(R2) = (X^2+1)^2 / (4X(X^2-1)). THEOREM.md section 2:
# for any rational X(R) the reduced X(2R) = A/B has odd numerator, even denominator, every later duplication
# is uncancelled, and  h(2R) = (1/2) log max(|A|,|B|) + xi(2R),  xi = sum_l 4^{-l-1} log(1 + w_l^2),
# w_l = min(|X_l|, 1/|X_l|) along the real orbit X_{l+1} = (X_l^2+1)^2/(4X_l(X_l^2-1)).
# Hence h(R) = h(2R)/4. Works for points whose ordinate is irrational (only X is used).
from fractions import Fraction as Fr
from mpmath import mp, mpf, log as mlog, fabs
from common import lg

mp.prec = 400


def dbl_X(X):
    X = Fr(X)
    return (X * X + 1) ** 2 / (4 * X * (X * X - 1))


def xi(Xr, steps=40):
    t = mpf(Xr.numerator) / mpf(Xr.denominator)
    s = mpf(0)
    for l in range(steps):
        w = min(fabs(t), 1 / fabs(t)) if t != 0 else mpf(0)
        s += mlog(1 + w * w) / mpf(4) ** (l + 1)
        t = (t * t + 1) ** 2 / (4 * t * (t * t - 1))
    return s


def hhat_X(X):
    """canonical height (THEOREM normalisation) of a point with normalised abscissa X = x/D (X != 0, +-1)."""
    X2 = dbl_X(X)
    h2 = 0.5 * lg(max(abs(X2.numerator), abs(X2.denominator))) + float(xi(X2))
    return h2 / 4
