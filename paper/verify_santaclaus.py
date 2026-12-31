"""Standalone exact rational and Q(sqrt(205)) verifier for the v3 Santa Claus
Configuration-LP integrality gap bound R <= 3 + (5*sqrt(205) - 41)/246 < 3.124346.

Uses only the Python 3.9+ standard library with zero floating-point arithmetic.
Run with: python3 -B verify_santaclaus.py
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without Python optimization (-O / PYTHONOPTIMIZE).")


def check(cond, msg="verification failure"):
    if not cond:
        raise AssertionError(msg)


class Quad205:
    """Exact element a + b * sqrt(205) in Q(sqrt(205))."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Q(a)
        self.b = Q(b)

    def __add__(self, other):
        o = other if isinstance(other, Quad205) else Quad205(other)
        return Quad205(self.a + o.a, self.b + o.b)

    def __radd__(self, other):
        return Quad205(other) + self

    def __sub__(self, other):
        o = other if isinstance(other, Quad205) else Quad205(other)
        return Quad205(self.a - o.a, self.b - o.b)

    def __rsub__(self, other):
        return Quad205(other) - self

    def __neg__(self):
        return Quad205(-self.a, -self.b)

    def __mul__(self, other):
        o = other if isinstance(other, Quad205) else Quad205(other)
        return Quad205(self.a * o.a + 205 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, other):
        return Quad205(other) * self

    def __truediv__(self, other):
        o = other if isinstance(other, Quad205) else Quad205(other)
        denom = o.a * o.a - 205 * o.b * o.b
        check(denom != 0, "division by zero in Q(sqrt(205))")
        return Quad205(
            (self.a * o.a - 205 * self.b * o.b) / denom,
            (self.b * o.a - self.a * o.b) / denom,
        )

    def __rtruediv__(self, other):
        return Quad205(other) / self

    def __eq__(self, other):
        o = other if isinstance(other, Quad205) else Quad205(other)
        return self.a == o.a and self.b == o.b

    def sign(self):
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        diff = self.a * self.a - 205 * self.b * self.b
        if self.a > 0:
            return 1 if diff > 0 else -1
        return -1 if diff > 0 else 1

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __le__(self, other):
        return (self - other).sign() <= 0

    def __gt__(self, other):
        return (self - other).sign() > 0

    def __ge__(self, other):
        return (self - other).sign() >= 0


ZERO, ONE = Q(0), Q(1)
HALF, THIRD, QUARTER = Q(1, 2), Q(1, 3), Q(1, 4)
B_RATE, EPS_VAL, M_VAL = Q(6, 13), Q(1, 6), Q(2, 3)
C_XFER = Q(3, 2)
G_TINY, G_MED, G_LARGE, G_BIG = Q(27, 40), Q(3, 2), Q(16, 9), Q(9, 4)
TINY = Q(1, 10**8)

CUT = Q(431, 500)
FULL = Q(173, 200)
END = Q(179, 200)
DISCOUNT = Q(9, 500)
TRI_STOP = Q(53, 400)


def subsets(seq, start=0):
    for r in range(start, len(seq) + 1):
        yield from combinations(seq, r)


def wall(d):
    return 123 * d * d + 41 * d - 7


def verify_exact_quadratic_field():
    """Verify exact coupled identities and peak = 39 directly in Q(sqrt(205))."""
    d = Quad205(Q(-41, 246), Q(5, 246))
    R = 3 + d
    s = Quad205(1) / d
    delta = 1 - 6 * d
    H = Quad205(13) / (2 + d)
    L = 6 + delta - H
    k = 6 + L / d
    K1 = 6 + L

    check(wall(d) == 0, "d must satisfy 123 d^2 + 41 d - 7 = 0")
    check(Quad205(Q(124345956570, 10**12)) < d < Quad205(Q(124345956571, 10**12)))
    check(R < Quad205(Q(3124346, 10**6)) < Quad205(Q(25, 8)) < Quad205(Q(319, 102)))
    check(s * d == 1 and (s - 6) * d == delta and H - 6 + L == delta)
    check(2 * H + H * d == 13 and 6 * (R - 1) == 13 - delta and (k - 6) * d == L)
    # Exact Case I surviving-triangle peak equality.
    peak = 5 * H + s * (1 + L / 3)
    check(peak == 39, "Case I surviving-triangle peak must equal 39 exactly")
    # Ordering and strict margins in Q(sqrt(205)).
    check(Quad205(0) < d < Quad205(EPS_VAL))
    check(Quad205(0) < L < delta < 2 * L)
    check(Quad205(6) < H < K1 < Quad205(Q(13, 2)) < k < s < Quad205(9))
    check(d < Quad205(CUT) < Quad205(FULL) < Quad205(END) < 1 - L / 6 < Quad205(1))
    check(delta - DISCOUNT > L > H - 6 > DISCOUNT)
    # Strict margin on the nine-item n=8 discounted case.
    margin_n8 = 39 - (4 * H + 12 + 10 * delta - DISCOUNT)
    check(Quad205(Q(635, 10**6)) < margin_n8 < Quad205(Q(636, 10**6)))
    # Removing the discount strictly fails n=8.
    check(4 * H + 12 + 10 * delta > 39)
    # Exact Case I witness limit at a = 1 - L/6.
    a = 1 - L / 6
    check(a > Quad205(END))
    check(4 * H + 6 * Q(1, 5) + delta < 26)
    check(H + 26 - 18 - 7 * L > 13)
    check(1 + d - L / (3 * EPS_VAL) > Quad205(Q(81, 100)))


def prices(d, e):
    J = 12 + 6 * e
    s, D, H = 6 * e / d, 6 * (e - d), J / (2 + d)
    L = 6 + D - H

    def g(u):
        if e == EPS_VAL and CUT <= u <= END:
            return 6 * max(CUT, u - DISCOUNT / 6) + D
        return min(s * u, 6 * u + D, H)

    return (
        g,
        lambda u: min((6 + L / d) * u, 6 * u + L),
        lambda t, u: J * u / (2 + t),
    )


def price_checks(lo, hi, e):
    J = 12 + 6 * e
    D, Dmin = 6 * (e - lo), 6 * (e - hi)
    H, Hmin = J / (2 + lo), J / (2 + hi)
    L, lmin = 6 + D - Hmin, 6 + Dmin - H
    K = 6 + L
    s, k = 6 * e / lo, 6 + L / lo

    check(ZERO < lo <= hi < e and ZERO < lmin <= L < Dmin <= D < 2 * lmin)
    check(6 + 3 * e < 6 + lmin / hi <= k < 6 * e / hi <= s)
    check(2 * s < 18 and hi < 1 - L / 6 and Hmin > 6)
    check(H < min(6 + lmin, J / 2))

    for d in (lo, hi):
        D0, H0 = 6 * (e - d), J / (2 + d)
        lam = 6 + D0 - H0
        g, h, linear = prices(d, e)
        check(g(d) == 6 * e and h(d) == 6 * d + lam)
        check(g(ONE - lam / 6) == H0 and h(ONE) == 6 + lam)
        check(linear(ZERO, ONE) == J / 2 and linear(e, ONE) == 6)
        check(linear(d, ONE) == H0 and 2 * H0 + H0 * d == J)
        check(6 * (2 + d) + D0 == J and H0 - 6 + lam == D0)
        points = [ZERO, d, CUT, FULL, END, END + TINY, ONE - lam / 6, ONE]
        check(points == sorted(points))
        check(list(map(g, points)) == sorted(map(g, points)))
        for u in points:
            raw = min(D0 * u / d, D0, H0 - 6 * u)
            bonus = g(u) - 6 * u
            if e == EPS_VAL and CUT <= u <= END:
                check(D0 - DISCOUNT <= bonus <= raw and raw == D0)
            else:
                check(bonus == raw)
            check(h(u) - 6 * u == min(lam * u / d, lam))
            check(linear(ZERO, u) - 6 * u == 3 * e * u)
            check(min(g(u), h(u)) >= H0 * u)
        # Nine-item witness from the previous pricing envelope.
        t, j = TINY, Q(1, 8)
        check(j + 8 * (j - t) >= 1 > j + 7 * (j - t) and 8 * (j - t) < 1)
        cost = 4 * H0 + g(1 - j - t) + g(j) + 8 * g(j - t)
        saving = DISCOUNT if e == EPS_VAL else ZERO
        check(cost == 4 * H0 + 12 + 10 * D0 - 54 * t - saving)
        check(cost < 3 * J)
        if e == EPS_VAL:
            # Surviving-triangle Case I witness at a = 1 - lam/6.
            a = 1 - lam / 6
            i = 1 - a - t
            priv = (1 - t) / 9
            check(0 < i < priv < d and a + i < 1 <= a + 2 * i and 2 * i < 1)
            check(i + 9 * priv >= 1 > i + 8 * priv and 9 * priv < 1)
            peak = 5 * H0 + (1 + lam / 3) / d
            check(5 * g(a) + 2 * g(i) + 9 * g(priv) == peak - 3 * t / d)
            check((3 * J - peak) * 3 * d * (2 + d) == wall(d))

    for d in (lo, hi):
        for t in (ZERO, d, e):
            check(J * max(d, t) / (2 + t) >= J * d / (2 + d))
            check(J * (2 + t) - J * t == 2 * J)
            check(6 * e >= J * d / (2 + d))

    def factor(n):
        return Q(n, n - 1)

    for n in range(2, 10):
        check(n * n - (n + 1) * (n - 1) == 1)
        check(1 / factor(n) == 1 - Q(1, n))

    for S_slope, E_int, cap in ((s, D, H), (k, L, K)):
        M = 9 + 3 * E_int
        check(max(6 * Q(r, r - 1) + r * E_int for r in range(3, 6)) <= M)
        check(S_slope * Q(6, 5) <= M < 12 <= 2 * cap < J)
        check(max(cap, S_slope * Q(3, 4)) <= 6 + 2 * E_int)
        check(2 * M + 3 * cap < 3 * J and 2 * M + cap < 2 * J)

    M, V = 9 + 3 * D, 6 + 2 * D
    check(J + 3 * D + 3 * H + V < 3 * J)
    check(3 * (4 + D) + 2 * V < 2 * J)

    r3 = max(8 + 3 * D + 6 + 5 * D, 7 + 3 * D + s)
    check(6 - 6 * s / 5 < 0 and 6 * s / 5 * (1 - EPS_VAL) == s)
    r4 = 6 * (M_VAL + factor(3) * (1 - M_VAL)) + 4 * D + s
    r5plus = 6 * M_VAL + D + factor(4) * s * (1 - M_VAL) + s
    check(r4 == 7 + 4 * D + s and r5plus == 4 + D + 4 * s / 9 + s)
    check(6 * (M_VAL + factor(2) * (1 - M_VAL)) == 8)
    check(factor(6) * (1 - Q(1, 6)) == 1 and 6 - 4 * s / 3 < 0)
    U = max(r3, r4, r5plus, 2 * H + 3 + D, H + M)
    check(3 + D + H < M and max(2 * H + 3 + D, H + M) <= U)
    check(U + max(s, V, M) < 2 * J and 2 * U + H < 3 * J and 3 * M + s < 3 * J)
    if e != EPS_VAL:
        check(5 * H + s * (1 + L / 3) < 3 * J)

    check(H + M + s < 2 * J and 4 * H < 2 * J and H + 2 * M < 2 * J)
    check((3 * s / 2 - 12) * HALF <= 2 * D and 2 * H + 12 + 4 * D < 2 * J)
    check(3 * H + 2 * M < 3 * J)

    if e == EPS_VAL:
        check(CUT + DISCOUNT / 6 == FULL < ONE - Q(1, 8) < END < 1 - L / 6)
        check(ONE - END < Q(1, 9) < lo < hi < Q(1, 8))
        check(4 * H + 12 + 9 * D < 3 * J)
        check(4 * H + 12 + 10 * D - DISCOUNT < 3 * J)
        check(4 * H + 6 + D + (s - 6) / 9 + s - DISCOUNT < 3 * J)
        for priv in (6 + 8 * D, s):
            check(4 * H + 6 + D + (s - 6) * (1 - END) + priv < 3 * J)
        check(6 - 48 * ONE / 7 < 0 and s - 9 * s / 8 < 0)
        check(4 * H + 6 * (FULL + Q(1, 8)) + 10 * D + 6 < 3 * J)
        check(4 * H + 6 * FULL + D + s / 9 + s < 3 * J)
        check(2 * s / 5 < Hmin and Hmin - 6 > DISCOUNT)
        check(factor(8) * (1 - Q(1, 8)) == factor(9) * (1 - Q(1, 9)) == 1)
        check(4 * H + 6 * Q(1, 5) + D < 2 * J)
        check(Dmin - DISCOUNT > L and Hmin - 6 > DISCOUNT and hi < TRI_STOP)
        check(4 * Hmin + 12 + 10 * Dmin > 3 * J)
        check(s - 6 - 9 * s / 8 < 0)
        check(min(lmin, 3 * e * (1 + lo - END)) > DISCOUNT)
        check(0 < TRI_STOP < e)
        check((J / (2 + TRI_STOP) - 6) / 5 > DISCOUNT)
        check(6 * CUT + Dmin + 6 * (1 + 2 * TRI_STOP) > J)
        check(6 * CUT + Dmin + DISCOUNT < Hmin)
    else:
        check(4 * H + 6 + 2 * D + s == 3 * J)

    a = Q(7, 8)
    small = 2 * s * (1 - a)
    check(6 - 2 * s < 0 and V < M)
    check(6 * a + D + small + s + max(small + s, M) < 2 * J)

    # Second stop (price h).
    N = 9 + 3 * L
    check(Hmin + 2 * J - 18 - 7 * L > J)
    check(K + N + k < 2 * J)
    check(K + 6 * Q(21, 25) + 2 * L + 2 * k < 2 * J)
    check(2 * k * Q(2, 5) <= K and K + 6 + 2 * L + K + k < 2 * J)
    pb = max(6 + 2 * L, k * Q(3, 2) * Q(29, 50))
    pc = max(6 + 4 * L, k * Q(5, 4) * Q(19, 25))
    check(K + 6 + 2 * L + pb + pc < 2 * J)
    a = Q(81, 100)
    check(6 * a + L + K >= N and 2 * k * (1 - a) < K)
    check(6 * a + L + 4 * k * (1 - a) + 2 * k < 2 * J)
    check(3 * k / 2 < 12 and 3 * K + k + 2 * L < 2 * J)

    # Configuration receipt checks.
    check(3 * e * (1 + lo) > D)
    check(lmin + 3 * e * (1 + lo - Q(7, 8)) > D)
    check(1 + lo - L / (3 * e) > Q(81, 100))
    check(2 * (H - 6) < Dmin)
    check(s * Q(2, 3) < 6 and k * Q(2, 3) < 6)
    check(3 * H + M + s < 3 * J)


def isolate(poly, l_end, r_end):
    check(poly(l_end) < 0 < poly(r_end))
    for _ in range(48):
        m = (l_end + r_end) / 2
        if poly(m) < 0:
            l_end = m
        else:
            r_end = m
    return l_end, r_end


def decimal_floor(x, places):
    return str(x.numerator * 10**places // x.denominator)


def verify_phase_diagram():
    lo, hi = isolate(wall, Q(12434, 10**5), Q(12435, 10**5))
    check(41**2 + 4 * 123 * 7 == 25 * 205)
    for x in (ZERO, ONE, -ONE):
        check((123 * x - 10) * (2 + x) - 13 * (15 * x - 1) == wall(x))
    price_checks(lo, hi, EPS_VAL)
    check(decimal_floor(lo, 12) == decimal_floor(hi, 12))
    old = lambda d: 256 * d * d + 38 * d - 9
    old_lo, old_hi = isolate(old, Q(127436, 10**6), Q(127437, 10**6))
    check(hi < Q(1, 8) < old_lo)
    check(Q(30901, 10**7) < old_lo - hi < old_hi - lo < Q(30902, 10**7))
    check(2 * 123 * lo + 41 > 0 and 512 * old_lo + 38 > 0)
    for d in (lo, hi, old_lo, old_hi):
        H, D = 7 - Q(13, 2) * d, 1 - 6 * d
        check(8 * d * (39 - (4 * H + 6 + D + (1 / d - 6) / 8 + 1 / d)) == old(d))
    print(
        "Fixed B=6/13: 3."
        + decimal_floor(lo, 12)
        + " < R < 3."
        + str(int(decimal_floor(hi, 12)) + 1)
    )

    for m, old_B, B in (
        (10, Q(8, 17), Q(1145, 2436)),
        (20, Q(229, 471), Q(8590, 17671)),
    ):
        d = ONE / m
        old_e = 1 / old_B - 2
        check(4 * (1 + old_e - d - old_e * d / 2) + 2 + 2 * (old_e - d) + (old_e / d - 1) == 6 + 3 * old_e)
        e = 1 / B - 2
        check(e == (5 + 2 * d - 8 / (2 + d)) / (4 / (2 + d) - 1 + 1 / d))
        check(4 / (2 + d) - 1 + 1 / d > 0 and 5 / (2 + d) - 2 + 1 / d > 0)
        check(B < old_B < HALF)
        price_checks(d, d, e)
        j, priv = d, d - TINY
        check(m * priv < 1 <= j + m * priv and j + (m - 1) * priv < 1)
        g = prices(d, e)[0]
        check(g(1 - j - TINY) == 6 * (1 - j - TINY) + 6 * (e - d))
        check(g(j) + m * g(priv) == 6 * e * (1 + m) - m * TINY * 6 * e / d)
        check(1 - j - TINY > END)
        print("Pricing boundary at 3+" + str(d) + ": old B=" + str(old_B) + ", new B=" + str(B))

    check(1 / B_RATE == 2 + EPS_VAL and 2 / B_RATE - 4 == THIRD)
    check([1 - (r - 2) * EPS_VAL for r in range(3, 7)] == [Q(5, 6), M_VAL, HALF, THIRD])
    check(6 * EPS_VAL == ONE and 2 / B_RATE - Q(5, 2) == Q(11, 6))
    check(2 / B_RATE - 3 == 1 + 2 * EPS_VAL == Q(4, 3))
    check(THIRD + M_VAL == 1 and 3 * THIRD == 1)
    check(4 + THIRD == 2 / B_RATE and Q(11, 6) - 1 == Q(5, 6) and Q(5, 6) + THIRD > 1)


def verify_batches_and_potentials():
    for r in range(2, 7):
        for hit in range(r + 1):
            check(int(hit > 0) == hit - max(hit - 1, 0))
    for hit, keep in enumerate((2, 1, 0, 0)):
        check(2 - keep == hit - int(hit == 3))

    def need(q):
        return ONE + 2 * q - q / B_RATE

    check([need(q) for q in range(1, 7)] == [Q(i, 6) for i in range(5, -1, -1)])
    for q in range(1, 7):
        check(2 * q <= q / B_RATE and need(q) == ONE - q * EPS_VAL)

    for a, j, k in product((ZERO, THIRD, HALF, M_VAL, ONE), repeat=3):
        check(a + j + ONE - ONE / B_RATE == a + j - Q(7, 6))
        check(a + j + k - ONE / B_RATE <= a - EPS_VAL)
        check(a + j + k + 2 - 2 / B_RATE <= a + j + k - ONE / B_RATE)
        check(a + Q(3, 2) - ONE / B_RATE == a - M_VAL <= min(a - EPS_VAL, THIRD))
        check(a + j + k + 2 - (M_VAL - ((ONE - a) + (ONE - j) + (ONE - k))) == 2 / B_RATE)
        for q in (2, 3):
            check(ONE + 2 * q - (ONE - a) - (ONE - j) - (a + j - Q(4, 3)) <= q / B_RATE)
        for q in (2, 3, 4):
            check(ONE + 2 * q - (ONE - a) - (a - THIRD) <= q / B_RATE)
    check(5 - 2 * THIRD == 2 / B_RATE and Q(3, 2) + 5 == 3 / B_RATE)
    for a in (THIRD, HALF, M_VAL):
        check(min(ONE + a, 2 - a) - Q(4, 3) == min(a - THIRD, M_VAL - a) <= EPS_VAL)
    for q in (2, 3):
        check(3 + (q - 2) * 2 + 1 == 2 * q <= q / B_RATE)
    check(1 + 2 * 2 - 2 * (1 - M_VAL) == 2 / B_RATE and Q(3, 2) + 4 + 1 == 3 / B_RATE)

    alpha = (2 * B_RATE - Q(3, 4)) / (HALF - B_RATE)
    check(HALF - B_RATE == Q(1, 26) and alpha == Q(9, 2) and C_XFER == alpha / 3 == Q(3, 2))
    check(Q(3, 5) * Q(5, 6) == HALF and M_VAL * M_VAL < HALF)
    for r in range(3, 7):
        check(M_VAL * Q(r, r - 1) <= ONE)

    def budget(rho):
        return (rho - B_RATE) / (HALF - B_RATE)

    check(budget(Q(3, 5)) == Q(18, 5) == G_BIG + 2 * G_TINY)
    check(budget(M_VAL) == Q(16, 3) == 3 * G_LARGE == 6 * Q(8, 9))
    check(2 * G_LARGE + 2 * G_TINY <= budget(M_VAL))
    check(2 * G_MED + 3 * G_TINY <= budget(M_VAL))
    check(G_TINY <= Q(8, 9) < ONE < G_MED <= G_LARGE <= G_BIG)
    for t in (ZERO, EPS_VAL, M_VAL):
        xfer = C_XFER - Q(3, 2) * t
        check(xfer >= ZERO and alpha * t + 3 * xfer == 3 * C_XFER)
        if t <= EPS_VAL:
            check(xfer >= Q(15, 2) * t and Q(15, 2) > G_BIG)

    leaf = G_TINY * EPS_VAL
    check(leaf == Q(9, 80) and C_XFER - ONE > leaf)
    for coef in (G_TINY, G_MED, G_LARGE, G_BIG):
        for a0 in (ZERO, ONE):
            check(ONE + (coef - 1) * a0 >= min(ONE, coef))
    for y in (ZERO, THIRD, M_VAL):
        check(HALF + C_XFER - 2 * y + (1 - y) / 2 == 1 + C_XFER - Q(5, 2) * y)
        check(C_XFER - (M_VAL - y) >= THIRD + y)
        check(1 - y - 2 * (M_VAL - y) == y - THIRD)
        check(1 - y - 3 * (M_VAL - y) == 2 * y - 1)
        check(y + (1 - y) / 3 >= THIRD)
    check(HALF + 3 * C_XFER - 2 == 3 and HALF + 2 * C_XFER - 2 * M_VAL == Q(13, 6))
    for q, end in ((1, THIRD), (2, M_VAL)):
        for y in (ZERO, end):
            check(ONE + C_XFER - Q(5, 2) * y + q * (THIRD + y) >= 2)
    check(2 * (EPS_VAL + EPS_VAL) >= HALF and 3 * EPS_VAL >= HALF)
    check(Q(2, 5) >= THIRD and EPS_VAL + 3 * leaf >= HALF and 5 * leaf >= HALF)
    check(ONE + 2 * (THIRD + EPS_VAL) >= 2 and C_XFER - THIRD > ONE)
    for c in (THIRD, Q(5, 6)):
        for p in (ZERO, ONE):
            gap = Q(7, 6) - c + p
            check(gap >= THIRD and c - p + gap == Q(7, 6) and c - p + 2 * gap >= C_XFER)
    check(Q(7, 6) + (G_BIG - ONE) * THIRD > C_XFER)

    def demand(k, r):
        return 3 * C_XFER - (ONE + C_XFER * k - Q(5, 2) * r)

    def child_lb(y):
        return min(Q(7, 6), G_MED * (THIRD + y))

    check(HALF + 4 * C_XFER - 2 == 3 * C_XFER)
    for y in (ZERO, M_VAL):
        check(Q(5, 6) + y >= G_MED * (THIRD + y))
    for r in (ZERO, ONE):
        p = ONE - r
        check(2 * child_lb(r / 3) >= ONE + r >= demand(3, r))
        check(THIRD + r / 3 + p >= M_VAL)
        check(G_BIG * (THIRD + r / 3) == C_XFER - Q(3, 4) * p)
        check(min(C_XFER - p, C_XFER, C_XFER - Q(3, 4) * p) >= demand(3, r))
    for r in (ZERO, THIRD):
        check(2 * child_lb(r / 2) >= demand(2, r))
    for r in (THIRD, M_VAL):
        check(THIRD + r / 2 >= HALF)
        check(2 * min(Q(7, 6), Q(5, 6) + r / 2, G_LARGE * (THIRD + r / 2)) >= demand(2, r))
    for y in (ZERO, M_VAL):
        check(4 * child_lb(y) >= demand(1, y))
    for y in (QUARTER, HALF):
        check(3 * child_lb(y) >= demand(1, y))
    for y in (ZERO, QUARTER):
        check(2 * (ONE - y) / 3 >= HALF and HALF + Q(7, 6) == 2 * Q(5, 6))
        check(ONE + 2 * child_lb(y) >= demand(1, y))
    for y in (EPS_VAL, THIRD):
        check(ONE - y - (M_VAL - y) == THIRD and 4 - (ONE - y) >= demand(1, y))

    for zv in (ZERO, EPS_VAL / 2):
        check(2 * (QUARTER + G_MED * zv) == HALF + 3 * zv <= Q(7, 6))
    check(G_LARGE + G_MED >= 3)
    for a in (THIRD, M_VAL):
        for y in (ZERO, EPS_VAL):
            check(a - y - 2 * (a - THIRD - y) == M_VAL - a + y)
            check(a - Q(5, 2) * y + 3 * (Q(5, 3) - a + y) == 5 - 2 * a + y / 2)
            check(a - Q(5, 2) * y + 2 * (Q(5, 3) - a + y) == Q(10, 3) - a - y / 2)
            check(a - Q(5, 2) * y + Q(5, 3) - a + y == Q(5, 3) - G_MED * y)
    for a, y in product((THIRD, HALF, M_VAL), (ZERO, EPS_VAL)):
        check(Q(4, 3) - a + y >= M_VAL)
        check(C_XFER - (a - THIRD - y) >= Q(5, 3) - a + y)
        check(G_BIG * (Q(4, 3) - a + y) >= Q(5, 3) - a + y)
    check(4 * C_XFER - G_MED * M_VAL > 3 * C_XFER and Q(5, 3) - Q(5, 2) * HALF > ZERO)
    for a in (THIRD, M_VAL):
        check(a - 3 * (a - THIRD) / 2 == HALF - a / 2 >= EPS_VAL)
    check(3 * EPS_VAL + Q(3, 4) >= G_MED * HALF)
    check(Q(10, 3) - M_VAL - Q(5, 2) * THIRD >= C_XFER)
    check(Q(5, 3) - Q(5, 2) * THIRD + Q(3, 4) >= C_XFER)
    check(3 * THIRD + Q(5, 4) > C_XFER + G_MED * THIRD)
    check(5 - 2 * M_VAL >= 2 * C_XFER)
    check(Q(10, 3) - M_VAL - EPS_VAL / 2 + Q(3, 4) >= 2 * C_XFER)
    check(Q(5, 3) - G_MED * EPS_VAL + 2 * THIRD + Q(5, 4) >= 2 * C_XFER)
    for y in (ZERO, EPS_VAL / 2, EPS_VAL):
        check(2 * (EPS_VAL - y) + M_VAL - (6 + 24 * y) * (EPS_VAL - y) == 24 * y * y)
    for n, expected in ((7, (Q(63, 20), Q(49, 16))), (8, (Q(10, 3), Q(25, 8)))):
        zmin = Q(n, 3 * (n - 2))
        lhs = 3 * zmin + n * QUARTER
        rhs = 2 * C_XFER + G_MED * Q(n - 6, 24)
        check((lhs, rhs) == expected and lhs > rhs)
    check(3 * THIRD + 9 * QUARTER == Q(13, 4) == 2 * C_XFER + G_MED * EPS_VAL)


def mat_rank(rows):
    basis = {}
    for row in rows:
        v = [Q(x) for x in row]
        for i in range(len(v)):
            val = v[i]
            if not val:
                continue
            if i not in basis:
                basis[i] = [x / val for x in v]
                break
            v = [a - val * b for a, b in zip(v, basis[i])]
    return len(basis)


def simplex_packing(cols, cap):
    items = sorted(cap)
    n, m = len(cols), len(items)
    a_mat = [[Q(i in s) for _, s, _ in cols] for i in items]
    tab = [row + [Q(i == j) for j in items] + [cap[i]] for row, i in zip(a_mat, items)]
    cost = [-c for _, _, c in cols] + [ZERO] * (m + 1)
    basis = list(range(n, n + m))
    while any(x < 0 for x in cost[:-1]):
        j = next(idx for idx, x in enumerate(cost[:-1]) if x < 0)
        k = min(
            (row[-1] / row[j], basis[i], i)
            for i, row in enumerate(tab)
            if row[j] > 0
        )[2]
        basis[k] = j
        piv = [x / tab[k][j] for x in tab[k]]
        for row in tab + [cost]:
            if row[j] and row is not tab[k]:
                fac = row[j]
                row[:] = [x - fac * y for x, y in zip(row, piv)]
        tab[k] = piv
    x_map = dict(zip(basis, (row[-1] for row in tab)))
    primal = [x_map.get(i, ZERO) for i in range(n)]
    dual = cost[n:-1]
    check(all(x >= 0 for x in primal + dual))
    obj = cost[-1]
    check(obj == sum(x * c for x, (_, _, c) in zip(primal, cols)))
    check(obj == sum(cap[i] * y for i, y in zip(items, dual)))
    return obj, primal


def vertex(label, *items):
    return label, frozenset(items)


def triangle(label, *items):
    return {vertex(label, *u) for u in combinations(items, 2)}


def build_columns(vertices):
    out = [(p, s, ONE) for p, s in sorted(vertices, key=lambda x: (x[0], sorted(x[1])))]
    by_player = defaultdict(set)
    for p, s in vertices:
        if len(s) == 2:
            by_player[p].update(s)
    for p, items in sorted(by_player.items()):
        for tri in combinations(sorted(items), 3):
            if all((p, frozenset(u)) in vertices for u in combinations(tri, 2)):
                out.append((p, frozenset(tri), Q(2)))
    return out


def capacities(verts, values):
    used = {i for _, s in verts if len(s) > 2 for i in s}
    return {i: (values[i] if i in used else ONE) for i in values}


def verify_local_and_config_packings():
    def check_packing(caps, cols):
        for i, cap in enumerate(caps):
            check(sum(w for s, w, _ in cols if i in s) <= cap)
        check(all(w >= 0 for _, w, _ in cols))
        return sum(w * mult for _, w, mult in cols)

    for b, c in ((ZERO, ZERO), (ONE, ZERO), (ONE, ONE)):
        check(check_packing([b, b, c], [((0, 1, 2), c, 2), ((0, 1), b - c, 1)]) == b + c)
    for j, k in ((THIRD, THIRD), (THIRD, M_VAL), (M_VAL, THIRD)):
        check(
            check_packing(
                [ONE, ONE, j, k],
                [((0, 1, 2), j, 2), ((0, 1, 3), k, 2), ((0, 1), ONE - j - k, 1)],
            )
            == ONE + j + k
        )
    k4_cols = [
        ((0, 1, 2), Q(7, 9), 2),
        ((0, 1, 3), Q(1, 9), 2),
        ((0, 2, 3), Q(1, 9), 2),
        ((1, 2, 3), Q(1, 9), 2),
    ]
    val_k4 = check_packing([ONE, ONE, ONE, THIRD], k4_cols)
    check(val_k4 == Q(20, 9) and 6 * val_k4 == Q(40, 3) > 13)


def verify_dynamic_lp_and_rank_witnesses():
    tiny = Q(1, 10**6)
    batch_lp_checks = 0
    cap_increases = 0
    for r in range(3, 7):
        vals = {i: Q(7, 6 * r) + tiny for i in range(r)}
        vals.update({r: ONE - tiny, r + 1: ONE - tiny})
        verts = {vertex(1, *range(r)), vertex(2, 0, r)} | triangle(3, 0, r, r + 1)
        before = capacities(verts, vals)
        cols = build_columns(verts)
        opt_old, x_old = simplex_packing(cols, before)
        for mask in subsets(range(r + 2)):
            u_set = set(mask)
            after_v = {v for v in verts if not (v[1] & u_set)}
            after_c = capacities(after_v, vals)
            check(all(after_c[i] >= before[i] for i in before))
            cap_increases += any(after_c[i] > before[i] for i in before)
            cols_new = build_columns(after_v)
            opt_new, _ = simplex_packing(cols_new, after_c)
            saved = ZERO
            for (_, s, c), x in zip(cols, x_old):
                h = len(s & u_set)
                if c == 2 or len(s) == 2:
                    saved += x * (h == len(s))
                else:
                    saved += x * max(h - 1, 0)
            loss_bound = sum(before[i] for i in u_set) - saved
            check(opt_old - opt_new <= loss_bound)
            batch_lp_checks += 1

    def check_system(verts, vals, given=None):
        cap = capacities(verts, vals)
        cols = build_columns(verts)
        if given is None:
            _, x_vec = simplex_packing(cols, cap)
        else:
            x_vec = [given.get(col, ZERO) for col in cols]
        pos = [(s, c, x) for (_, s, c), x in zip(cols, x_vec) if x > 0]
        pairs = [(s, x) for s, c, x in pos if len(s) == 2]
        extra = [(s, c, x) for s, c, x in pos if c == 2 or len(s) > 2]
        load = {i: sum(x for s, _, x in pos if i in s) for i in cap}
        tight = {i for i in cap if load[i] == cap[i]}
        check(mat_rank([[i in s for s, _, _ in pos] for i in tight]) == len(pos))

        adj = {i: set() for i in cap}
        for (i, j), _ in pairs:
            adj[i].add(j)
            adj[j].add(i)
        signs = []
        todo = set(cap)
        while todo:
            start = todo.pop()
            sgn = {start: 1}
            queue = [start]
            odd = False
            for u in queue:
                for w in adj[u]:
                    if w in sgn:
                        odd |= sgn[w] == sgn[u]
                    else:
                        todo.remove(w)
                        sgn[w] = -sgn[u]
                        queue.append(w)
            if set(sgn) <= tight and not odd:
                check(sum(len(adj[u]) for u in sgn) == 2 * (len(sgn) - 1))
                signs.append(sgn)
        check(len(signs) == len(tight) - len(pairs))
        proj = [[sum(sgn.get(i, 0) for i in s) for s, _, _ in extra] for sgn in signs]
        check(mat_rank(proj) == len(extra))
        owners = {}

        def assign(j, seen):
            for r_idx, row in enumerate(proj):
                if row[j] and r_idx not in seen:
                    seen.add(r_idx)
                    if r_idx not in owners or assign(owners[r_idx], seen):
                        owners[r_idx] = j
                        return True
            return False

        check(all(assign(j, set()) for j in range(len(extra))))
        check(len(owners) == len(extra))
        check(all(load[i] <= cap[i] for i in cap))
        mu = defaultdict(Q)
        for items, mult, w in pos:
            fac = HALF if mult == 2 or len(items) == 2 else (
                Q(3, 5) if any(vals[i] > M_VAL for i in items) else M_VAL
            )
            for i in items:
                mu[i] += fac * w
        check(all(sum(mu[i] for i in s) <= 1 for _, s in verts))
        return pos

    a, t = Q(499, 1000), Q(1, 100)
    z = (a - t) / 7
    values = {0: a, 1: a, 2: Q(9, 10), 3: Q(9, 10), 4: Q(9, 10), 5: Q(9, 10)}
    verts = triangle(0, 0, 2, 3) | triangle(1, 1, 4, 5)
    weights = {(0, frozenset([0, 2, 3]), Q(2)): t, (1, frozenset([1, 4, 5]), Q(2)): t}
    for j in range(7):
        h = 6 + 3 * j
        values.update({h: a, h + 1: a - z, h + 2: Q(46, 100)})
        v = vertex(h, 0, 1, h)
        u = vertex(h + 1, h, h + 1, h + 2)
        verts.update([v, u])
        weights[v + (ONE,)] = z
        weights[u + (ONE,)] = a - z
    pos = check_system(verts, values, weights)
    d_row = defaultdict(Q)
    for s, c, w in pos:
        if c == 2:
            for i in s:
                d_row[i] += C_XFER - C_XFER * w
        else:
            for i in s:
                d_row[i] += G_LARGE * w
    share = QUARTER + C_XFER * z
    for root in (0, 1):
        check(d_row[root] < 3 * C_XFER <= d_row[root] + 7 * share)
    for j in range(7):
        check(d_row[6 + 3 * j] >= 2 * share)

    lp_checked = 0
    for sz, light in enumerate((Q(2, 5), Q(3, 10), Q(6, 25), Q(99, 500)), 3):
        vals = {i: (light if i < 7 else ONE - TINY) for i in range(12)}
        for shift in range(7):
            vv = set()
            for j in range(3):
                vv.add(vertex(j, *((i + shift + 2 * j) % 7 for i in range(sz))))
                vv |= triangle(j + 3, j if sz == 3 else 7, 8 + j, 9 + j)
            for j in range(5):
                vv.add(vertex(6 + j, j, 7 + (shift + 2 * j) % 5))
            check_system(vv, vals)
            lp_checked += 1
    check(batch_lp_checks == 480 and cap_increases and lp_checked == 28)


def verify_augmented_homology():
    def boundary(face, w):
        return {face[:k] + face[k + 1 :]: ((-1) ** k) * w[v] for k, v in enumerate(face)}

    def independent(face, edges):
        return not any(pair in edges for pair in combinations(face, 2))

    def orient(face):
        if len(set(face)) != len(face):
            return 0
        return (-1) ** sum(a > b for a, b in combinations(face, 2))

    inf_eta = 100

    @lru_cache(None)
    def eta(items, edges):
        groups = [[] for _ in range(len(items) + 1)]
        for face in subsets(items):
            if independent(face, edges):
                groups[len(face)].append(face)
        ones = dict.fromkeys(items, ONE)
        ranks = [0]
        for k in range(1, len(groups)):
            rows = [
                [row.get(f, ZERO) for f in groups[k - 1]]
                for row in (boundary(g, ones) for g in groups[k])
            ]
            ranks.append(mat_rank(rows))
        ranks.append(0)
        for k, faces in enumerate(groups):
            if len(faces) > ranks[k] + ranks[k + 1]:
                return k
        return inf_eta

    verts = tuple(range(5))
    for w in ([Q(i + 1, 5) for i in verts], [Q(i % 3, 4) for i in verts]):
        bd = {f: boundary(f, w) for f in subsets(verts)}
        co = defaultdict(dict)
        for f, row in bd.items():
            for g, x in row.items():
                co[g][f] = x
        total_p = sum(x * x for x in w)
        for f in bd:
            sq = defaultdict(Q)
            lap = defaultdict(Q)
            for g, x in bd[f].items():
                for h, y in bd[g].items():
                    sq[h] += x * y
                for h, y in co[g].items():
                    lap[h] += x * y
            for g, x in co[f].items():
                for h, y in bd[g].items():
                    lap[h] += x * y
            check(not any(sq.values()))
            check({h: x for h, x in lap.items() if x} == {f: total_p})

    for f in subsets((2, 3, 4)):
        bd = boundary((0, 1) + f, [ONE] * 5)
        check(bd.pop((1,) + f) == ONE and bd.pop((0,) + f) == -ONE)
        check(bd == {(0, 1) + u: x for u, x in boundary(f, [ONE] * 5).items()})

    checked_graphs = 0
    for n in range(5):
        items = tuple(range(n))
        for edges in subsets(list(combinations(items, 2))):
            eset = frozenset(edges)
            j = eta(items, eset)
            checked_graphs += 1
            if any(not any(i in e for e in eset) for i in items):
                check(j == inf_eta)
            if 0 < j < inf_eta:
                for e in eset:
                    kept = tuple(
                        i
                        for i in items
                        if i not in e and not any(i in f and set(f) & set(e) for f in eset)
                    )
                    sub_e = frozenset((a, b) for a, b in eset if a in kept and b in kept)
                    check(eta(items, eset - {e}) <= j or eta(kept, sub_e) <= j - 1)
                w = [Q((i + len(eset)) % 4, 3) for i in items]
                p = [x * x for x in w]
                k_mat = [
                    [
                        Q((i == k) + sum(i in e and k in e for e in eset) + (i % 2) * (k % 2))
                        for k in items
                    ]
                    for i in items
                ]
                row_kp = [sum(k_mat[i][k] * p[k] for k in items) for i in items]
                check(sum(p) <= j * max(row_kp))
                g_chain = {
                    f: Q(1 + sum(f), 3) * ((-1) ** max(f))
                    for f in combinations(items, j)
                    if independent(f, eset)
                }
                norm_acc = ZERO
                for d_face in combinations(items, j - 1):
                    xv = [
                        orient((i,) + d_face) * g_chain.get(tuple(sorted((i,) + d_face)), ZERO)
                        for i in items
                    ]
                    norm_acc += sum(y * y for y in xv)
                    edge_sum = sum((w[u] * xv[v] - w[v] * xv[u]) ** 2 for u, v in eset)
                    full_sum = sum(
                        k_mat[u][v] * (w[u] * xv[v] - w[v] * xv[u]) ** 2
                        for u, v in combinations(items, 2)
                    )
                    gram = sum(
                        k_mat[u][v] * w[u] * w[v] * xv[u] * xv[v]
                        for u, v in product(items, repeat=2)
                    )
                    check(edge_sum <= full_sum == sum(row_kp[i] * xv[i] ** 2 for i in items) - gram)
                    check(gram >= ZERO)
                check(norm_acc == j * sum(v * v for v in g_chain.values()))

    c5 = frozenset([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])
    check(eta(tuple(range(5)), c5) == eta(tuple(range(5)), c5 - {(0, 1)}) == 2)
    check(eta((), frozenset()) == 0 and checked_graphs == 76)


def verify_multi_triangle_barriers():
    for n, offsets in ((7, (0, 1, 3)), (15, (0, 1, 4))):
        lines = [frozenset((i + j) % n for j in offsets) for i in range(n)]
        mat = [[int(i in t) for t in lines] for i in range(n)]
        check(mat_rank(mat) == n and all(sum(row) * THIRD == 1 for row in mat))
        check(all(len(a & b) <= 1 for a, b in combinations(lines, 2)))
        check(all(len(a | b) == 5 for a, b in combinations(lines, 2) if a & b))
        for a, b in combinations(lines, 2):
            if a & b:
                u = a | b
                check(sum(t <= u for t in lines) == 2)
                if n == 7:
                    left = set(range(n)) - u
                    check(len(left) == 2 and sum(left <= t for t in lines) == 1)
        if n == 7:
            check(all(len(a & b) == 1 + 2 * (a == b) for a, b in product(lines, repeat=2)))
            for q in (2, 3, 4):
                for r, full in ((5, 2), (6, 4), (7, 7)):
                    check(all(sum(t <= set(x) for t in lines) == full for x in combinations(range(n), r)))
                    if r <= 1 + 2 * q:
                        if r == 5:
                            check(1 + 2 * q + 3 - 7 * THIRD <= 2 * (q + 1))
                        else:
                            check(1 + 2 * q - full * THIRD <= 2 * q)
        else:
            u = lines[0] | lines[1]
            v = lines[7] | lines[8]
            check(len(u) == len(v) == 5 and not (u & v))
            check([i for i, t in enumerate(lines) if t <= u | v] == [0, 1, 4, 7, 8, 11])
            check(1 / Q(9, 19) - 2 == Q(1, 9))
            check(1 - 2 * THIRD == 3 * Q(1, 9) and 2 - 6 * THIRD == 0)
            # Disjoint-pair numerical wall for q = 2, 3, 4 (all subsets of size 3q-1).
            for q, full in ((2, 2), (3, 4), (4, 7)):
                size = 3 * q - 1
                check(max(sum(t <= set(x) for t in lines) for x in combinations(range(n), size)) == full)
                check(B_RATE * (size - THIRD * full) >= q)
            # Scope caveat at q = 5 internal: 14 of 15 points contain 12 lines -> 14 - 4 = 10 = 2*5.
            check(max(sum(t <= set(x) for t in lines) for x in combinations(range(n), 14)) == 12)
            check(14 - 12 * THIRD == 10)

    e = 1 / Q(15, 32) - 2
    check(e == Q(2, 15))
    for m in range(1, 4):
        check(m * THIRD - Q(1, 5) <= 2 * m * e)
        for r in range(m):
            check(r * THIRD <= (2 * r + 1) * e)
            if r + 1 < m:
                check((r + 1) * THIRD <= (2 * r + 3) * e)
        for q_tuple in product((2, 3, 4), repeat=m):
            check(sum(1 + 2 * a - 2 * THIRD for a in q_tuple) - Q(1, 5) <= (2 + e) * sum(q_tuple))

    branches = [({i, 3 + 4 * i, 4 + 4 * i}, {4 + 4 * i, 5 + 4 * i, 6 + 4 * i}) for i in range(3)]
    groups = [a | b for a, b in branches]
    check(all(len(s) == 5 for s in groups) and len(set.union(*groups)) == 15)
    check({0, 1, 2} <= set.union(*groups))
    check((5 - 2 * THIRD) * B_RATE == 2)
    check((5 - 2 * THIRD) * Q(7, 15) == Q(91, 45))
    check((5 - 2 * THIRD) * Q(15, 32) == Q(65, 32))

    # K4, C5, and Petersen checks.
    rows = [tuple(i != j for i in range(4)) for j in range(4)]
    check(mat_rank(rows) == 4 and all(sum(r) * THIRD == ONE for r in rows) and 5 - 4 * THIRD < 2 / B_RATE)
    ring = [(i, (i + 1) % 5) for i in range(5)]
    pet = ring + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    for n, edges, degree in ((5, ring, 2), (10, pet, 3)):
        mat = [[int(i in e) for e in edges] for i in range(n)]
        check(mat_rank(mat) == n and all(sum(r) == degree for r in mat))
        check(all(sum(len(set(a) & set(b)) for b in edges) * Q(1, 2 * degree) == 1 for a in edges))
        check(Q(len(edges), 2 * degree) == Q(n, 4) > B_RATE * Q(n, 2))
    check(mat_rank(list(zip(*mat))) == 10 and all(sum(row) == 2 for row in zip(*mat)) and 2 * HALF > M_VAL)
    check(4 * (C_XFER - C_XFER * QUARTER) == 3 * C_XFER and 3 * (C_XFER - C_XFER * THIRD) < 3 * C_XFER)


def verify_receipts():
    for n in (3, 4):
        for split in range(n + 1):
            values = [ONE] * split + [ZERO] * (n - split)
            for mask in subsets(range(n)):
                if n == 4 and not mask:
                    continue
                frozen = [values[i] for i in range(n) if i not in mask]
                ticket = sum(values[i] for i in mask)
                if len(frozen) >= 2:
                    ticket += sum(frozen[1:])
                check(ticket >= sum(values[1:]))
    for wp, wa in (
        (B_RATE, 2 * B_RATE),
        (Q(7, 15), Q(14, 15)),
        (HALF, ONE),
        (Q(2, 3), Q(4, 5)),
        (HALF, Q(3, 4)),
    ):
        cols = [(0, frozenset(ab), wp) for ab in combinations(range(3), 2)]
        cols.append((0, frozenset(range(3)), wa))
        val, _ = simplex_packing(cols, dict.fromkeys(range(3), ONE))
        check(val == max(3 * wp / 2, wa))
    for u in (ONE - TINY, Q(99, 100)):
        check(HALF + u / 2 < 1 and 1 - u / 2 == 1 - 3 * u / 6)
    for parts in product((1, 2, 3), repeat=4):
        amounts = sorted([Q(i, 10) for i in parts], reverse=True)
        for want in range(1, 1 + sum(parts)):
            x = Q(want, 10)
            paid = []
            for cap in amounts:
                paid.append(min(cap, x - sum(paid)))
            check(sum(paid) == x)
            for z in range(5):
                check(sum(paid[z:]) == max(ZERO, x - sum(amounts[:z])))
    for values in (
        (ONE - TINY, ONE - TINY, ONE - TINY, THIRD + 2 * TINY),
        (Q(9, 10), Q(7, 8), Q(5, 6), HALF),
        (Q(13, 18) + TINY,) * 4,
    ):
        for mask in subsets(range(4)):
            keep = set(range(4)) - set(mask)
            cols = build_columns({vertex(0, *s) for s in combinations(keep, 2)})
            cap = {i: values[i] if mask else (THIRD if i == 3 else ONE) for i in keep}
            val, _ = simplex_packing(cols, cap)
            check(6 * (val + sum(values[i] for i in mask)) > 13)


if __name__ == "__main__":
    verify_exact_quadratic_field()
    verify_phase_diagram()
    verify_batches_and_potentials()
    verify_local_and_config_packings()
    verify_dynamic_lp_and_rank_witnesses()
    verify_augmented_homology()
    verify_multi_triangle_barriers()
    verify_receipts()
    print("PASS: Q(sqrt(205)), stops, receipts, local LP, batches, trees, ABM, homology, barriers")
    print("PASS")
