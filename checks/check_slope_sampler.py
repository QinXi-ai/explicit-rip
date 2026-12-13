"""Exact parameter checks and small-field regressions for proof/samplers.tex.

Run with Python 3.9 or newer. The finite tests exercise the slope identities
and the hit pattern. The asymptotic list bound needs the proof in the note.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import lcm, log2


def check_rates(D, accelerated):
    # Use unreduced fractions to avoid a large gcd at each step.
    a, b = 3, 400 * D
    counts = [0, 0]
    while (b - a) * (1000 * D) > b:
        low = 5 * a < 3 * b if accelerated else 17 * a <= 10 * b
        scale = 200 if low else (16 if accelerated else 140)
        step = a if low else b - a
        rate, den = a * scale, b * scale
        if not accelerated:
            assert 200 * step <= rate and 140 * step <= den - rate
        # The common denominator of h, kappa and r here is 20 * den.
        h = 20 * rate + 21 * step
        kappa = 44 * step
        assert 2 * h - kappa == 40 * rate - 2 * step
        assert 0 < rate + step < den and h < 20 * den
        if accelerated and not low:
            assert 20 * den - h > 2 * kappa
            assert h - 10 * den > 2 * kappa
        else:
            assert h > 85 * kappa
            assert 20 * den - h > 60 * kappa
            assert (h - 4 * kappa) * (800 * D) > 3 * 20 * den
        counts[int(not low)] += 1
        a, b = rate + step, den
    assert 0 < (b - a) * (1000 * D) <= b
    return tuple(counts)


def check_parameters(D, external, accelerated, expected_counts):
    gamma, Gamma = F(1, 100 * D), F(1, 1000 * D)
    sigma, R = gamma / 32, 200 * D
    counts = check_rates(D, accelerated)
    assert counts == expected_counts
    B = sum(counts)
    M1 = (2 * R**2) ** B
    M2 = M1 * (1000 * D)
    assert R * gamma == 2 and M2 * Gamma == M1
    assert F(1, R - 1) <= 9 * gamma / 16
    assert 3 * gamma / 4 - 9 * gamma / 16 - 2 * sigma == gamma / 8
    assert 7 * gamma / 8 - 3 * gamma / 4 == gamma / 8
    assert 0 < sigma < 1 and 4 * F(1, 200) - F(1, 20) == -F(3, 100)

    # J=2 gives the worst side-information penalty for every J >= 2.
    for J in (2, 2**40):
        b = 1000 * D * J
        assert gamma * b == 10 * J and gamma - F(2, b) >= 7 * gamma / 8
        assert lcm(2 * D, b * M1, b * M2) == b * M2
        n0 = M2 * (2 * J.bit_length() - 2)
        for omega, M, n in ((1, M1, n0), (1000 * D, M2, b * n0)):
            l0, remainder = divmod(n0, omega * R ** (2 * B))
            assert not remainder and n % l0 == 0
            assert l0 == 2**B * (n0 // M)
            assert n % (l0 * R ** (2 * B)) == 0

    # Entries are exponents of J for U, V_*, their product and inverse error.
    for table, (u, v, total, target) in enumerate(external):
        assert u + v == total
        # The first MDS recovery threshold is constant or proportional to b.
        assert u - table >= target and v >= target
        if table == 0:
            assert 2 * target == total
    mode = "accelerated" if accelerated else "standard"
    print(f"D={D} {mode}  B={counts[0]}+{counts[1]}={B}  "
          f"log2(M1)={log2(M1):.5f}  log2(M2)={log2(M2):.5f}")


def check_field(q, modulus):
    def multiply(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x >= q:
                x ^= modulus
            y >>= 1
        return z

    field = range(q)
    mul = [[multiply(x, y) for y in field] for x in field]
    inv = {x: mul[x].index(1) for x in range(1, q)}
    div = {(x, y): mul[x][inv[y]] for x in field for y in inv}
    regular = degenerate = 0
    for u, u1, u2 in permutations(field, 3):
        beta = div[u2 ^ u, u1 ^ u]
        assert beta not in (0, 1)
        for v, v1 in permutations(field, 2):
            theta = div[v1 ^ v, u1 ^ u]
            seen = set()
            for x, y in product(field, repeat=2):
                if x in (v, v1) or y in (u, u1, u2):
                    continue
                a, b = div[y ^ u, x ^ v], div[y ^ u1, x ^ v]
                c, e = div[y ^ u2, x ^ v], div[y ^ u, x ^ v1]
                assert c == mul[1 ^ beta][a] ^ mul[beta][b]
                assert inv[e] == theta ^ div[1 ^ mul[theta][b], a]
                assert x == v ^ div[u1 ^ u, b ^ a]
                assert y == mul[a][x ^ v] ^ u
                assert (a, b) not in seen
                seen.add((a, b))
                regular += 1
                degenerate += int(mul[theta][b] == 1)
    assert regular == q**2 * (q - 1) ** 2 * (q - 2) ** 2 * (q - 3)
    assert degenerate * (q - 2) == regular
    print(f"GF({q})  {regular} regular corners, {degenerate} degenerate quotients")


def check_grids(rows, cols):
    grid = list(product(range(rows), range(cols)))
    for mask in range(1 << len(grid)):
        hits = {(i, j) for k, (i, j) in enumerate(grid) if mask >> k & 1}
        corners = {(i, j) for i, j in hits
                   if any((i, w) in hits for w in range(cols) if w != j)
                   and sum((u, j) in hits for u in range(rows) if u != i) >= 2}
        if corners:
            continue
        small_columns = {i for i, j in hits
                         if sum((u, j) in hits for u in range(rows)) <= 2}
        assert len(small_columns) <= 2 * cols
        assert all(sum((i, v) in hits for v in range(cols)) <= 1
                   for i in range(rows) if i not in small_columns)
    print(f"{rows} x {cols}  {1 << len(grid)} regular-hit grids")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    # Current paper. Other parameter sets below are historical and optional.
    current = ((1, 1, 2, 1), (4, 3, 7, 3))
    check_parameters(3200, current, False, (2493, 1966))
    check_parameters(3200, current, True, (2497, 218))
    baseline = ((F(33, 2), F(33, 2), 33, F(33, 2)), (7, 6, 13, 6))
    smaller = ((3, 3, 6, 3), (4, 3, 7, 3))
    check_parameters(32768, baseline, False, (2960, 2290))
    check_parameters(32768, baseline, True, (2964, 254))
    check_parameters(3072, smaller, False, (2485, 1960))
    check_parameters(3072, smaller, True, (2489, 218))
    check_field(4, 0b111)
    check_field(8, 0b1011)
    check_grids(3, 3)
    check_grids(4, 3)
    check_grids(5, 2)
