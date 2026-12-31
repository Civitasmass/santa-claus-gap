"""Exact rational arithmetic verifier for the restricted Santa Claus bound.

Uses only the Python 3 standard library with zero floating-point arithmetic.
Checks every rational inequality, coupled algebraic identity, exact radical
barrier polynomial, finite case split, dynamic-capacity LP batch update,
rank-and-tree assignment witness, local/configuration receipt, and small-graph
augmented homology property used in main.tex.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from random import Random

ZERO = Q(0)
ONE = Q(1)
HALF = Q(1, 2)
THIRD = Q(1, 3)
QUARTER = Q(1, 4)

D_RAT = Q(13, 102)
D_LOW = Q(637, 5000)
R_RAT = 3 + D_RAT
B_RATE = Q(6, 13)
EPS_VAL = ONE / B_RATE - 2
M_VAL = ONE - 2 * EPS_VAL
S_RAT = ONE / D_RAT
DELTA_RAT = ONE - 6 * D_RAT
H_RAT = 7 - Q(13, 2) * D_RAT
L_SLOPE = Q(31, 5)
H_SHIFT = Q(3, 10) * D_RAT
M_COST = Q(39, 4)
U_COST = Q(65, 4)
C_XFER = Q(3, 2)

G_TINY = Q(27, 40)
G_MED = Q(3, 2)
G_LARGE = Q(16, 9)
G_BIG = Q(9, 4)


def barrier_poly(x):
    return 256 * x * x + 38 * x - 9


def make_prices(d):
    s = ONE / d
    delta = ONE - 6 * d
    cap = 7 - Q(13, 2) * d
    h = Q(3, 10) * d
    return (
        lambda u: min(s * u, 6 * u + delta, cap),
        lambda u: min(Q(13, 2) * u, L_SLOPE * u + h),
        lambda u: 6 * u,
    )


def subsets(seq, start=0):
    for r in range(start, len(seq) + 1):
        yield from combinations(seq, r)


def verify_prices_and_stops():
    assert (R_RAT, S_RAT, DELTA_RAT, H_RAT) == (
        Q(319, 102),
        Q(102, 13),
        Q(4, 17),
        Q(1259, 204),
    )
    assert (EPS_VAL, M_VAL) == (Q(1, 6), Q(2, 3))
    assert Q(17, 5) - R_RAT == Q(139, 510)
    assert (H_RAT - DELTA_RAT) / 6 == Q(1211, 1224) == ONE - D_RAT / 12

    # Isolate the positive root d* = (sqrt(2665) - 19) / 256.
    d_lo_tight = Q(127436085924, 10**12)
    d_hi_tight = Q(127436085925, 10**12)
    assert Q(1, 8) < D_LOW < d_lo_tight < d_hi_tight < D_RAT
    assert barrier_poly(D_LOW) < 0 and barrier_poly(d_lo_tight) < 0
    assert barrier_poly(d_hi_tight) > 0 and barrier_poly(D_RAT) > 0
    assert 19 * 19 + 256 * 9 == 2665
    assert barrier_poly(D_RAT) * (102**2) == 16
    assert 2 * 256 * D_LOW + 38 > 0

    # Coupled symbolic identities verified across the parameter interval.
    for x in (D_LOW, d_lo_tight, d_hi_tight, D_RAT):
        s_x = ONE / x
        delta_x = ONE - 6 * x
        cap_x = 7 - Q(13, 2) * x
        a0_x = ONE - x / 12
        h_x = Q(3, 10) * x
        assert ZERO < x < a0_x < ONE
        assert s_x * x == ONE
        assert (s_x - 6) * x == delta_x
        assert cap_x - 6 + x / 2 == delta_x
        assert 6 * (2 + x) == 13 - delta_x
        assert 6 * a0_x + delta_x == cap_x
        assert 6 * x + delta_x == ONE < cap_x
        assert L_SLOPE * x + h_x == Q(13, 2) * x
        assert 2 * (cap_x - 6) > delta_x
        peak_x = 4 * cap_x + 6 + delta_x + (s_x - 6) / 8 + s_x
        assert (39 - peak_x) * 8 * x == barrier_poly(x)

        g, l, f = make_prices(x)
        for u in (ZERO, Q(1, 8), x, HALF, a0_x, ONE):
            assert f(u) <= g(u) <= min(8 * u, 6 * u + QUARTER, 7 - Q(13, 2) * D_LOW)
            assert f(u) <= l(u) <= Q(13, 2) * u
            assert l(u) - f(u) == min(u / 2, u / 5 + h_x)
            assert l(u) - f(u) >= max((ONE / 5 + h_x) * u, min(u, x) / 2)
            if u <= a0_x:
                assert g(u) - f(u) == min((s_x - 6) * u, delta_x)
                assert g(u) - f(u) >= max(delta_x * u, min(u, x) / 2)
            if u >= a0_x:
                assert g(u) - f(u) >= cap_x - 6

        # Sharp nine-item bundle witness approaching the three-step peak.
        tiny = Q(1, 10**6)
        j = Q(1, 8)
        priv = j - tiny
        assert j + 8 * priv >= ONE > j + 7 * priv and 8 * priv < ONE
        assert (
            peak_x - (4 * cap_x + g(ONE - j - tiny) + g(j) + 8 * g(priv))
            == (6 + 8 * s_x) * tiny
        )

    assert 39 - (4 * H_RAT + 6 + DELTA_RAT + (S_RAT - 6) / 8 + S_RAT) == Q(1, 663)

    # Worst-endpoint checks for the remaining strict inequalities on [D_LOW, D_RAT].
    s_max = ONE / D_LOW
    delta_max = ONE - 6 * D_LOW
    cap_max = 7 - Q(13, 2) * D_LOW
    cap_min = H_RAT
    delta_min = DELTA_RAT
    h_max = H_SHIFT
    assert s_max < 8 and delta_max < QUARTER and 6 < cap_min <= cap_max < Q(25, 4)

    for r in (3, 4, 5):
        assert 6 * Q(r, r - 1) + r * QUARTER <= M_COST
    assert 8 * Q(6, 5) <= M_COST < 2 * cap_min <= 2 * cap_max < 13
    assert 4 * cap_max < 26 and Q(13, 2) * 4 == 26
    assert 2 * M_COST + 3 * cap_max < 39

    # First-stop four-set bound.
    priv_cap = Q(13, 2)
    assert max(cap_max, 6 + 2 * QUARTER, 8 * Q(3, 2) * HALF) <= priv_cap
    four_val_min = (39 - 3 * delta_max - 3 * cap_max - priv_cap) / 6
    assert four_val_min > ONE / B_RATE
    assert 39 - (6 / B_RATE + 3 * DELTA_RAT + 3 * H_RAT + priv_cap) == Q(19, 68)

    # First-stop single-explosion bound U = 65/4.
    for a in (HALF, ONE):
        assert 6 * a + QUARTER + 10 * (ONE - a) + 8 <= U_COST
        assert 6 * (a + Q(4, 3) * (ONE - a)) + Q(5, 4) + 8 <= U_COST
    assert 8 * Q(5, 4) == 10
    assert 6 * (ONE + Q(5, 24)) + ONE + 8 == U_COST
    assert 6 * (ONE + QUARTER) + ONE + max(6 + Q(5, 4), 8 * Q(6, 5) * Q(19, 24)) <= U_COST
    assert 6 * (ONE + QUARTER) + Q(3, 4) + 8 == U_COST
    for i in (QUARTER, ONE):
        assert 6 * (ONE + i) + Q(3, 4) + Q(32, 3) * (ONE - i) <= U_COST
    assert M_COST + priv_cap == U_COST
    assert 6 * (ONE + Q(11, 24)) + Q(3, 4) + 6 + Q(3, 4) == U_COST
    assert M_COST + 12 * (ONE - Q(11, 24)) == U_COST

    # First-stop triangle without complete four-set.
    assert U_COST + 8 < 26 and 3 * M_COST + 8 < 39
    assert 3 * 6 - 16 > 0 and 5 * cap_max + 16 * D_RAT / 12 + s_max < 39
    assert 39 - (5 * H_RAT + 16 * D_RAT / 12 + S_RAT) == Q(59, 468)
    small_pair = 6 * HALF + QUARTER
    assert small_pair == Q(13, 4)
    assert U_COST + max(priv_cap, M_COST, cap_max + small_pair) <= 26
    assert max(2 * cap_max + small_pair, cap_max + max(M_COST, cap_max + small_pair)) <= U_COST
    assert 2 * U_COST + cap_max < 39
    assert cap_max + M_COST + 8 < 26 and cap_max + 2 * M_COST < 26
    assert Q(3, 2) * 8 == 12 and 2 * cap_max + 12 + 4 * delta_max < 26
    assert small_pair + cap_max < M_COST and 3 * cap_max + 2 * M_COST < 39
    assert 4 * cap_max + 12 + 9 * delta_max < 39
    assert 39 - (4 * H_RAT + 12 + 9 * DELTA_RAT) == Q(10, 51)
    for slope in (S_RAT, s_max):
        assert slope - 6 > 0 > slope - 6 - 8 * slope / 7
        for j in (ZERO, Q(1, 8), ONE):
            assert (slope - 6) * j + slope * min(ONE, 8 * (ONE - j) / 7) <= (
                slope - 6
            ) / 8 + slope

    # Middle-stop triangle bound and configuration excess checks.
    assert Q(13, 2) * Q(3, 4) <= L_SLOPE + 2 * (Q(3, 10) * D_LOW)
    assert L_SLOPE + h_max < Q(13, 2)
    mid_val_min = (26 - 7 * h_max) / L_SLOPE - 3
    assert cap_min + 6 * mid_val_min > 13
    assert H_RAT + 6 * mid_val_min - 13 == Q(467, 6324)
    assert (ONE + D_LOW) * min(delta_min, ONE / 5 + Q(3, 10) * D_LOW) > delta_max
    assert 2 * (cap_min - 6) > delta_max

    # Terminal value thresholds and size bounds.
    assert ONE / B_RATE - ONE == ONE + EPS_VAL
    assert 2 / B_RATE - 3 == Q(4, 3)
    assert 2 / B_RATE - 4 == THIRD
    assert 2 / B_RATE - Q(5, 2) == Q(11, 6)
    sizes = range(3, 7)
    top_bound = {r: ONE - (r - 2) * EPS_VAL for r in sizes}
    assert [top_bound[r] for r in sizes] == [Q(5, 6), M_VAL, HALF, THIRD]
    assert all((r - 1) * EPS_VAL < ONE for r in sizes) and 6 * EPS_VAL == ONE
    print("CHECK 1 PASS: Prices, radical barrier, and stop inequalities")


def verify_batches_and_potentials():
    # Dynamic-capacity loss formula and spoke saving thresholds.
    for r in range(2, 7):
        for hit in range(r + 1):
            assert int(hit > 0) == hit - max(hit - 1, 0)
    for hit, keep in enumerate((2, 1, 0, 0)):
        assert 2 - keep == hit - int(hit == 3)

    def need(q):
        return ONE + 2 * q - q / B_RATE

    assert [need(q) for q in range(1, 7)] == [Q(i, 6) for i in range(5, -1, -1)]
    for q in range(1, 7):
        assert 2 * q <= q / B_RATE and need(q) == ONE - q * EPS_VAL

    # Pair, triangle, two-triangle, and exceptional-triangle batch inequalities.
    for a, j, k in product((ZERO, THIRD, HALF, M_VAL, ONE), repeat=3):
        assert a + j + ONE - ONE / B_RATE == a + j - Q(7, 6)
        assert a + j + k - ONE / B_RATE <= a - EPS_VAL
        assert a + j + k + 2 - 2 / B_RATE <= a + j + k - ONE / B_RATE
        assert a + Q(3, 2) - ONE / B_RATE == a - M_VAL <= min(a - EPS_VAL, THIRD)
        assert a + j + k + 2 - (M_VAL - ((ONE - a) + (ONE - j) + (ONE - k))) == 2 / B_RATE
        for q in (2, 3):
            assert ONE + 2 * q - (ONE - a) - (ONE - j) - (a + j - Q(4, 3)) <= q / B_RATE
        for q in (2, 3, 4):
            assert ONE + 2 * q - (ONE - a) - (a - THIRD) <= q / B_RATE
    assert 5 - 2 * THIRD == 2 / B_RATE and Q(3, 2) + 5 == 3 / B_RATE
    for a in (THIRD, HALF, M_VAL):
        assert min(ONE + a, 2 - a) - Q(4, 3) == min(a - THIRD, M_VAL - a) <= EPS_VAL

    # ABM Gram matrix rows and larger-column incidence coefficient budgets.
    alpha = (2 * B_RATE - Q(3, 4)) / (HALF - B_RATE)
    assert HALF - B_RATE == Q(1, 26) and alpha == Q(9, 2)
    assert C_XFER == alpha / 3 == Q(3, 2)
    assert Q(3, 5) * Q(5, 6) == HALF and M_VAL * M_VAL < HALF
    for r in range(3, 7):
        assert M_VAL * Q(r, r - 1) <= ONE

    def budget(rho):
        return (rho - B_RATE) / (HALF - B_RATE)

    assert budget(Q(3, 5)) == Q(18, 5) == G_BIG + 2 * G_TINY
    assert budget(M_VAL) == Q(16, 3) == 3 * G_LARGE == 6 * Q(8, 9)
    assert 2 * G_LARGE + 2 * G_TINY <= budget(M_VAL)
    assert 2 * G_MED + 3 * G_TINY <= budget(M_VAL)
    assert G_TINY <= Q(8, 9) < ONE < G_MED <= G_LARGE <= G_BIG
    for t in (ZERO, EPS_VAL, M_VAL):
        xfer = C_XFER - Q(3, 2) * t
        assert xfer >= ZERO and alpha * t + 3 * xfer == 3 * C_XFER
        if t <= EPS_VAL:
            assert xfer >= Q(15, 2) * t and Q(15, 2) > G_BIG

    # Branch induction inequalities.
    leaf = G_TINY * EPS_VAL
    assert leaf == Q(9, 80)
    assert HALF + 3 * C_XFER - 2 == 3 and HALF + 2 * C_XFER - 2 * M_VAL == Q(13, 6)
    for q, end in ((1, THIRD), (2, M_VAL)):
        for y in (ZERO, end):
            assert ONE + C_XFER - Q(5, 2) * y + q * (THIRD + y) >= 2
    assert 2 * (EPS_VAL + EPS_VAL) >= HALF and 3 * EPS_VAL >= HALF
    assert Q(2, 5) >= THIRD and EPS_VAL + 3 * leaf >= HALF and 5 * leaf >= HALF
    assert ONE + 2 * (THIRD + EPS_VAL) >= 2 and C_XFER - THIRD > ONE
    for c in (THIRD, Q(5, 6)):
        for p in (ZERO, ONE):
            gap = Q(7, 6) - c + p
            assert gap >= THIRD and c - p + gap == Q(7, 6) and c - p + 2 * gap >= C_XFER
    assert Q(7, 6) + (G_BIG - ONE) * THIRD > C_XFER

    # Unit-root potential cases.
    def demand(k, r):
        return 3 * C_XFER - (ONE + C_XFER * k - Q(5, 2) * r)

    def child_lb(y):
        return min(Q(7, 6), G_MED * (THIRD + y))

    assert HALF + 4 * C_XFER - 2 == 3 * C_XFER
    for y in (ZERO, M_VAL):
        assert Q(5, 6) + y >= G_MED * (THIRD + y)
    for r in (ZERO, ONE):
        p = ONE - r
        assert 2 * child_lb(r / 3) >= ONE + r >= demand(3, r)
        assert THIRD + r / 3 + p >= M_VAL
        assert G_BIG * (THIRD + r / 3) == C_XFER - Q(3, 4) * p
        assert min(C_XFER - p, C_XFER, C_XFER - Q(3, 4) * p) >= demand(3, r)
    for r in (ZERO, THIRD):
        assert 2 * child_lb(r / 2) >= demand(2, r)
    for r in (THIRD, M_VAL):
        assert THIRD + r / 2 >= HALF
        assert 2 * min(Q(7, 6), Q(5, 6) + r / 2, G_LARGE * (THIRD + r / 2)) >= demand(2, r)
    for y in (ZERO, M_VAL):
        assert 4 * child_lb(y) >= demand(1, y)
    for y in (QUARTER, HALF):
        assert 3 * child_lb(y) >= demand(1, y)
    for y in (ZERO, QUARTER):
        assert 2 * (ONE - y) / 3 >= HALF and HALF + Q(7, 6) == 2 * Q(5, 6)
        assert ONE + 2 * child_lb(y) >= demand(1, y)
    for y in (EPS_VAL, THIRD):
        assert ONE - y - (M_VAL - y) == THIRD and 4 - (ONE - y) >= demand(1, y)

    # Auxiliary trees and nonunit-root potential cases.
    for zv in (ZERO, EPS_VAL / 2):
        assert 2 * (QUARTER + G_MED * zv) == HALF + 3 * zv <= Q(7, 6)
    assert G_LARGE + G_MED >= 3
    for a, y in product((THIRD, HALF, M_VAL), (ZERO, EPS_VAL)):
        assert Q(4, 3) - a + y >= M_VAL
        assert C_XFER - (a - THIRD - y) >= Q(5, 3) - a + y
        assert G_BIG * (Q(4, 3) - a + y) >= Q(5, 3) - a + y
    assert 4 * C_XFER - G_MED * M_VAL > 3 * C_XFER
    assert Q(5, 3) - Q(5, 2) * HALF > ZERO
    for a in (THIRD, M_VAL):
        assert a - 3 * (a - THIRD) / 2 == HALF - a / 2 >= EPS_VAL
    assert 3 * EPS_VAL + Q(3, 4) >= G_MED * HALF
    assert Q(10, 3) - M_VAL - Q(5, 2) * THIRD >= C_XFER
    assert Q(5, 3) - Q(5, 2) * THIRD + Q(3, 4) >= C_XFER
    assert 3 * THIRD + Q(5, 4) > C_XFER + G_MED * THIRD
    assert 5 - 2 * M_VAL >= 2 * C_XFER
    assert Q(10, 3) - M_VAL - EPS_VAL / 2 + Q(3, 4) >= 2 * C_XFER
    assert Q(5, 3) - G_MED * EPS_VAL + 2 * THIRD + Q(5, 4) >= 2 * C_XFER
    for y in (ZERO, EPS_VAL / 2, EPS_VAL):
        assert 2 * (EPS_VAL - y) + M_VAL - (6 + 24 * y) * (EPS_VAL - y) == 24 * y * y
    for n, expected in ((7, (Q(63, 20), Q(49, 16))), (8, (Q(10, 3), Q(25, 8)))):
        zmin = Q(n, 3 * (n - 2))
        lhs = 3 * zmin + n * QUARTER
        rhs = 2 * C_XFER + G_MED * Q(n - 6, 24)
        assert (lhs, rhs) == expected and lhs > rhs
    assert 3 * THIRD + 9 * QUARTER == Q(13, 4) == 2 * C_XFER + G_MED * EPS_VAL
    print("CHECK 2 PASS: Spoke batches, ABM Gram bounds, and tree potentials")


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
    """Exact rational primal-dual simplex solver with Bland's rule."""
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
    assert all(x >= 0 for x in primal + dual)
    obj = cost[-1]
    assert obj == sum(x * c for x, (_, _, c) in zip(primal, cols))
    assert obj == sum(cap[i] * y for i, y in zip(items, dual))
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
            assert sum(w for s, w, _ in cols if i in s) <= cap
        assert all(w >= 0 for _, w, _ in cols)
        return sum(w * mult for _, w, mult in cols)

    for b, c in ((ZERO, ZERO), (ONE, ZERO), (ONE, ONE)):
        assert check_packing([b, b, c], [((0, 1, 2), c, 2), ((0, 1), b - c, 1)]) == b + c
    for j, k in ((THIRD, THIRD), (THIRD, M_VAL), (M_VAL, THIRD)):
        assert (
            check_packing(
                [ONE, ONE, j, k],
                [((0, 1, 2), j, 2), ((0, 1, 3), k, 2), ((0, 1), ONE - j - k, 1)],
            )
            == ONE + j + k
        )
    assert Q(7, 12) + 3 * EPS_VAL > ONE and Q(7, 12) + THIRD + EPS_VAL > ONE

    # Direct complete four-set packing weights: 7/9 omitting item 3, 1/9 on others.
    k4_cols = [
        ((0, 1, 2), Q(7, 9), 2),
        ((0, 1, 3), Q(1, 9), 2),
        ((0, 2, 3), Q(1, 9), 2),
        ((1, 2, 3), Q(1, 9), 2),
    ]
    val_k4 = check_packing([ONE, ONE, ONE, THIRD], k4_cols)
    assert val_k4 == Q(20, 9) and 6 * val_k4 == Q(40, 3) > 13
    # Terminal exclusion of a nonunit item in a complete four-set.
    assert Q(3, 2) + 3 + 2 == 3 / B_RATE
    assert Q(3, 2) + 1 + 2 + 2 == 3 / B_RATE
    assert Q(3, 2) + 1 + 3 + 3 < 4 / B_RATE

    # Configuration row receipts across coverage masks and sampled item values.
    rng = Random(319102)
    tiny = Q(1, 10**6)
    row_tests = 0
    for d in (D_LOW, Q(127436085925, 10**12), D_RAT):
        g, l, f = make_prices(d)
        cap_d = 7 - Q(13, 2) * d
        delta_d = ONE - 6 * d
        cut_d = ONE - d / 12
        mid_min = (26 - Q(21, 10) * d) / L_SLOPE - 3

        def receipt(vals, covered, cap_vec):
            keep = set(range(len(vals))) - set(covered)
            cols = build_columns({vertex(0, *s) for s in combinations(keep, 2)})
            opt, _ = simplex_packing(cols, {i: cap_vec[i] for i in keep})
            return 6 * opt + sum(f(vals[i]) for i in covered)

        for vals in (
            (Q(9, 10), Q(7, 8), Q(5, 6), HALF),
            (ONE - tiny, ONE - tiny, ONE - tiny, THIRD + 2 * tiny),
            (Q(13, 18) + tiny,) * 4,
        ):
            for paid in subsets(range(4)):
                caps = list(vals) if paid else [ONE, ONE, ONE, vals[-1]]
                assert receipt(vals, paid, caps) > 13
                row_tests += 1

        for pair_val in (mid_min + tiny, Q(6, 5), Q(4, 3) + tiny):
            vals = (ONE - tiny, pair_val / 2, pair_val / 2)
            for paid in subsets(range(3)):
                assert cap_d + receipt(vals, paid, vals) > 13
                row_tests += 1

        samples = [ZERO, tiny, d - tiny, d, d + tiny, HALF, cut_d - tiny, cut_d, ONE - tiny]
        for _ in range(150):
            early = [rng.choice(samples) for _ in range(rng.randrange(5))]
            mid = [rng.choice(samples) for _ in range(rng.randrange(4))]
            caps_cnt = sum(x >= cut_d for x in early)
            left = 3 + d - sum(early) - sum(mid)
            if not (caps_cnt >= 2 or (not caps_cnt and sum(early) > d) or left < 2):
                continue
            excess = sum(g(x) - 6 * x for x in early) + sum(l(x) - 6 * x for x in mid)
            assert excess >= delta_d
            row_tests += 1

    # Fano-plane numerical barrier at B = 6/13.
    fano = [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
    assert all(sum(i in v for v in fano) * THIRD == ONE for i in range(7))
    assert all(len(v & w) == 1 for v, w in combinations(fano, 2))
    assert B_RATE * (5 - 2 * THIRD) == 2 and 5 - 2 / B_RATE == 2 * THIRD
    assert Q(7, 15) * (5 - 2 * THIRD) == Q(91, 45) > 2
    assert Q(15, 32) * (5 - 2 * THIRD) == Q(65, 32) > 2
    print(f"CHECK 3 PASS: Local/K4 packings (40/3 > 13), {row_tests} row checks, Fano barrier")


def verify_dynamic_lp_and_rank_witnesses():
    # Dynamic-capacity batch update test across all hit masks for sizes 3..6.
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
            assert all(after_c[i] >= before[i] for i in before)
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
            assert opt_old - opt_new <= loss_bound
            batch_lp_checks += 1

    # Full rank + bipartite tree basis + Gram check helper.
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
        assert mat_rank([[i in s for s, _, _ in pos] for i in tight]) == len(pos)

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
                assert sum(len(adj[u]) for u in sgn) == 2 * (len(sgn) - 1)
                signs.append(sgn)
        assert len(signs) == len(tight) - len(pairs)
        proj = [[sum(sgn.get(i, 0) for i in s) for s, _, _ in extra] for sgn in signs]
        assert mat_rank(proj) == len(extra)
        return pos

    # Two isolated nonunit roots sharing both halves of seven auxiliary trees.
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
        assert d_row[root] < 3 * C_XFER <= d_row[root] + 7 * share
    for j in range(7):
        assert d_row[6 + 3 * j] >= 2 * share

    # Random LP extreme points checking full column rank on the tree-sign basis.
    rng = Random(319102)
    lp_checked = 0
    for _ in range(30):
        light = rng.choice((Q(2, 5), Q(3, 10), Q(6, 25), Q(99, 500)))
        sz = {Q(2, 5): 3, Q(3, 10): 4, Q(6, 25): 5, Q(99, 500): 6}[light]
        vals = {i: (light if i < 7 else ONE - Q(1, 10**4)) for i in range(12)}
        vv = set()
        for j in range(3):
            vv.add(vertex(j, *rng.sample(range(7), sz)))
            vv |= triangle(
                j + 3, rng.randrange(7) if sz == 3 else 7, *rng.sample(range(8, 12), 2)
            )
        for j in range(5):
            vv.add(vertex(j + 6, rng.randrange(7), rng.randrange(7, 12)))
        check_system(vv, vals)
        lp_checked += 1

    # Fano 7-triangle Gram rank check.
    fano = [frozenset((i + j) % 7 for j in (0, 1, 3)) for i in range(7)]
    assert mat_rank([[i in s for s in fano] for i in range(7)]) == 7
    print(
        f"CHECK 4 PASS: {batch_lp_checks} dynamic LP batch updates "
        f"({cap_increases} capacity rises), {lp_checked} tree-rank systems"
    )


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

    # Weighted augmented Laplacian identity on the 5-vertex simplex.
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
            assert not any(sq.values())
            assert {h: x for h, x in lap.items() if x} == {f: total_p}

    # Edge-prefix boundary formula for deletion/explosion.
    for f in subsets((2, 3, 4)):
        bd = boundary((0, 1) + f, [ONE] * 5)
        assert bd.pop((1,) + f) == ONE and bd.pop((0,) + f) == -ONE
        assert bd == {(0, 1) + u: x for u, x in boundary(f, [ONE] * 5).items()}

    # Exhaustive check on all 76 simple graphs on 0..4 vertices plus C5.
    checked_graphs = 0
    for n in range(5):
        items = tuple(range(n))
        for edges in subsets(list(combinations(items, 2))):
            eset = frozenset(edges)
            j = eta(items, eset)
            checked_graphs += 1
            if any(not any(i in e for e in eset) for i in items):
                assert j == inf_eta
            if 0 < j < inf_eta:
                for e in eset:
                    kept = tuple(
                        i
                        for i in items
                        if i not in e and not any(i in f and set(f) & set(e) for f in eset)
                    )
                    sub_e = frozenset((a, b) for a, b in eset if a in kept and b in kept)
                    assert eta(items, eset - {e}) <= j or eta(kept, sub_e) <= j - 1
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
                assert sum(p) <= j * max(row_kp)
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
                    assert edge_sum <= full_sum == sum(row_kp[i] * xv[i] ** 2 for i in items) - gram
                    assert gram >= ZERO
                assert norm_acc == j * sum(v * v for v in g_chain.values())

    c5 = frozenset([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])
    assert eta(tuple(range(5)), c5) == eta(tuple(range(5)), c5 - {(0, 1)}) == 2
    assert eta((), frozenset()) == 0
    print(f"CHECK 5 PASS: Augmented homology, Laplacian, and ABM on {checked_graphs} graphs + C5")


def main():
    verify_prices_and_stops()
    verify_batches_and_potentials()
    verify_local_and_config_packings()
    verify_dynamic_lp_and_rank_witnesses()
    verify_augmented_homology()
    print(
        f"SUMMARY: R = {R_RAT}, B = {B_RATE}, "
        f"gain over 17/5 = {Q(17, 5) - R_RAT}, three-step slack = {Q(1, 663)}"
    )
    print("PASS")


if __name__ == "__main__":
    main()
