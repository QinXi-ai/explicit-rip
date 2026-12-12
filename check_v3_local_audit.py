"""Exact arithmetic and finite tests for the local RIP proof.

Run with Python 3.10+. No third-party libraries or source tables are used.
The small Walsh tests check identities, not the asymptotic RIP estimate.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations


def ratio_endpoints():
    # Normalize dimensions by n. Every quantity checked is affine on the
    # nested intervals / triangle below, so endpoint tests suffice.
    count = 0
    for p in (F(47, 100), F(1, 2)):
        t = 3 * p - 1
        for delta in (F(0), F(1, 32)):  # delta = 1/n, plus its limit
            assert p - F(1, 8) - F(15, 2) * delta > t / 8
            assert p - F(1, 6) > F(3, 10) > t / 4
            budget = t / 4 - 3 * delta
            assert budget >= 0
            for k, b in ((F(0), F(0)), (budget, F(0)), (F(0), budget)):
                for w in (-k / 2, (1 - 2 * p) / 3):
                    assert w >= -k / 2
                    assert p + w - b > F(1, 3)
                    assert p + w <= (1 - w) / 2
                    for h in (p + w, (1 - w) / 2):
                        # Full ratio set forces min(H,n-H) <= w+2k+2.
                        assert min(h, 1 - h) >= p + w > w + 2 * k + 2 * delta
                        # A proper ratio set yields two incompatible bounds.
                        assert h - (2 * w + 4 * k) >= 12 * delta
                        assert 2 * (p + w - b) - (h + 3 * w + 4 * k + 2 * delta) >= 10 * delta
                        count += 1
    print(f"Ratio and rank bounds verified at {count} nested endpoints.")


def exponents():
    d, s = 3200, 112
    r, nu = d - 39, F(2 * d, 3)  # coefficients of log2(T)
    assert F(147, 100) * (nu + F(2, 32)) <= r <= F(3, 2) * nu
    assert (3 * r - 4 * nu) / 8 - 118 == F(17, 24)
    # The +2 rounding loss in nu costs at most 2 in the bias. The LHS
    # grows by less than 2^12 per extra bit, the RHS by 2^17.
    assert (64 * (32 * r + 1)) ** 12 <= 2 ** (17 * 32)
    assert 2 * s <= nu and s <= 118 and F(s - 1, 100) > 1
    layer_loss, cap = F(".022"), F(".80")
    energy_loss = (1 + 2 * 11) * (2 * layer_loss + 2 * cap)
    assert energy_loss == F("37.812") and energy_loss + cap + layer_loss < 39
    dense_loss = energy_loss + layer_loss
    dual_loss = 2 * s - 3 - 2 * s * F(".81")
    assert dual_loss - dense_loss == F("1.726")
    assert F(".81") - cap == F(".01") > F(".008")
    print(f"Walsh contradiction has T-exponent margin {dual_loss - dense_loss}.")


def product(left, right):
    out = defaultdict(int)
    for i, x in left.items():
        for j, y in right.items():
            out[i + j] += x * y
    return dict(out)


def linear(*terms):
    out = defaultdict(int)
    for factor, poly in terms:
        for key, value in poly.items():
            out[key] += factor * value
    return {key: value for key, value in out.items() if value}


def certificate():
    # Expand directly in six real variables a_i. Exponents use base 13,
    # since the total degree never exceeds 12. Independent sign averaging
    # simply discards every monomial with at least one odd exponent.
    units = [13**i for i in range(6)]
    s = {e: 1 for e in units}
    w = {2 * e: 1 for e in units}
    s2, w2 = product(s, s), product(w, w)
    s4, w3 = product(s2, s2), product(w2, w)
    p = linear((160, w3), (-120, product(w2, s2)), (22, product(w, s4)),
               (-1, product(s2, s4)))
    square = product(p, p)
    w6 = product(w3, w3)
    defect = linear((12800, w6), (-1, square))
    sos = defaultdict(int)
    for i in units:
        q = {4 * j: -1 if i == j else 1 for j in units}
        for key, coeff in product(q, q).items():
            sos[4 * i + key] += 9079 * coeff
    for i, j in combinations(units, 2):
        diff = {2 * i: 1, 2 * j: -1}
        pair = {6 * i + 2 * j: 20238, 4 * i + 4 * j: 20238 + 20254,
                2 * i + 6 * j: 20238}
        for key, coeff in product(product(diff, diff), pair).items():
            sos[key] += coeff
    expected = {"411": 64374, "321": 98684, "3111": 112488, "222": 173196,
                "2211": 88900, "21111": 297240, "111111": 320400}
    assert len(w6) == 462 and set(sos) <= set(w6)
    seen = set()
    for key, multiplicity in w6.items():
        powers = sorted((key // e % 13 for e in units), reverse=True)
        assert all(v % 2 == 0 for v in powers)
        label = "".join(str(v // 2) for v in powers if v)
        seen.add(label)
        residual = defect.get(key, 0) - sos.get(key, 0)
        assert residual == expected.get(label, 0), (label, residual)
        if len(label) >= 3:
            assert residual >= 400 * multiplicity
    assert len(seen) == 11
    # For the perturbation estimate, expand the univariate polynomial
    # independently of the even-power projection.
    coeff = {0: 160, 1: -120, 2: 22, 3: -1}
    cost = sum(abs(v) for k, v in product(coeff, coeff).items() if k)
    assert cost == 66209 and (4 - cost * F(1, 100000)) / 25600 > F(1, 10000)
    assert F("1.01") / 9 < F(1, 8) and F(".99")**2 / F("3.01") > F(3, 10)
    assert (F(7, 8) + F(3, 10)) / 2 == F(47, 80) > F(".5001")
    print("All 462 even monomials of degree 12 and the support gap verified.")


def inner(x, y):
    return sum(a.conjugate() * b for a, b in zip(x, y))


def norm2(x):
    # Small Gaussian integers are exactly representable in binary64.
    assert int(x.real) == x.real and int(x.imag) == x.imag and abs(x) <= 4096
    return int(x.real) ** 2 + int(x.imag) ** 2


def dual_identity():
    # G=F_2^4, T=4. The upper triangular change of variables makes the
    # pairing nonsymmetric. Leave the Walsh columns unnormalized.
    group, rows = range(16), range(4)
    phases = (1, 1j, -1, -1j)

    def chi(x, y):
        return (-1) ** ((x & (y ^ (y >> 1))).bit_count())

    def column(x, j):
        return tuple((-1) ** ((j & i).bit_count() + (x >> i & 1)) for i in rows)

    spaces = {frozenset([0])}
    for x in group:
        spaces |= {u | {x ^ y for y in u} for u in spaces}
    assert len(spaces) == 67
    columns = {(y, j): column(y, j) for y in group for j in rows}
    right = {(y, j): phases[(y + j) % 4] for y, j in columns if (y + j) % 3}
    assert len({y for y, _ in right}) < len(right)
    count = 0
    for u in spaces:
        ann = [w for w in group if all(chi(x, w) == 1 for x in u)]
        assert len(ann) * len(u) == len(group)
        for x0 in group:
            v = sorted(x0 ^ t for t in u)
            if x0 != v[0]:
                continue
            chosen = [x for x in v if x % 3] or v[:1]
            left = {x: tuple(phases[x % 4] * a for a in column(x, x % 4)) for x in chosen}
            z = {y: tuple(sum(chi(x, y) * a[i] for x, a in left.items()) for i in rows)
                 for y in group}
            assert sum(norm2(a) for vec in z.values() for a in vec) == 16 * len(left) * 4
            direct = sum(f * chi(x, y) * inner(a, columns[y, j])
                         for (y, j), f in right.items() for x, a in left.items())
            dual = sum(f * inner(z[y], columns[y, j]) for (y, j), f in right.items())
            assert direct == dual
            total = sum(norm2(inner(z[y], col)) ** 112 for (y, j), col in columns.items())
            assert norm2(dual) ** 112 <= len(right) ** 223 * total
            for w in ann:
                assert all(z[y ^ w] == tuple(chi(x0, w) * a for a in z[y]) for y in group)
                shifted = sum(norm2(inner(z[y ^ w], col)) ** 112
                              for (y, j), col in columns.items())
                assert shifted == total
            count += 1
    assert count == 307
    print(f"Dual identities checked on all {count} affine subspaces of F_2^4.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O to enable the checks.")
    ratio_endpoints()
    exponents()
    certificate()
    dual_identity()
