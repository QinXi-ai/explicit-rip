"""Finite regressions for V3_SLOPE_AUDIT.md. Python 3.10+, standard library.

These tests isolate the quantifiers and algebra. The asymptotic estimates
and the existence of sufficiently large parameters require the proof.
"""

from collections import Counter
from fractions import Fraction
from itertools import product


class Field:
    """GF(2^n) in a polynomial basis, with a verified primitive generator."""

    def __init__(self, n, modulus):
        self.order = (1 << n) - 1
        self.log = [None] * (1 << n)
        self.exp = []
        a = 1
        for i in range(self.order):
            assert self.log[a] is None
            self.log[a] = i
            self.exp.append(a)
            a <<= 1
            if a > self.order:
                a ^= modulus
        assert a == 1

    def mul(self, x, y):
        return self.exp[(self.log[x] + self.log[y]) % self.order] if x and y else 0

    def power(self, x, k):
        return self.exp[(self.log[x] * k) % self.order] if x else 0

    def subfield(self, size):
        assert self.order % (size - 1) == 0
        return [0] + self.exp[:: self.order // (size - 1)]


def conditional_evaluations():
    """Enumerate all lists and optimize over *all* fixed conditional laws."""
    mul = Field(5, 0x25).mul
    worst = []
    for side in (0, 1):
        # X=(a,b), Y=low bit of b. A bit of each mask indexes one word.
        masks = [[0] * 32 for _ in range(3)]
        for a, b in product(range(32), range(side, 32, 2)):
            for i, row in enumerate(masks):
                row[a ^ mul(i, b)] |= 1 << (32 * a + b)
        # A source depending on i can be uniform on its zero fiber, giving
        # probability one at each address with the same 1/16 atom cap.
        assert all(mask.bit_count() == 16 for row in masks for mask in row)
        best = 0
        for x, y, z in product(*masks):
            levels = (x | y | z, (x & y) | (x & z) | (y & z), x & y & z)
            # A linear objective with atom cap 1/16 is maximized by filling
            # the 16 heaviest words. Count those words by their hit levels.
            score = sum(min(16, level.bit_count()) for level in levels)
            best = max(best, score)
        worst.append(Fraction(best, 3 * 16))
    assert worst == [Fraction(19, 48)] * 2
    assert max(worst) <= Fraction(1, 3) + Fraction(3**2, 16)
    print("Conditional MDS, 65536 singleton list triples: fixed cap 1/16",
          "gives 19/48, seed-dependent cap 1/16 allows 1.")


def corner_free_optimum(weights, cap):
    """Maximize the residual hit mass of a point (x,y)=(0,5).

    Include both singular sets for free. A regular column of degree >=3
    can only use rows of regular degree one. Enumerate the other columns,
    tracking their capacities by dynamic programming.
    """
    best = 0
    for thin_flags in product((0, 1), repeat=3):
        thin = [v for v in (1, 2, 3) if thin_flags[v - 1]]
        thick = [v for v in (1, 2, 3) if not thin_flags[v - 1]]
        dp = {(0,) * len(thin): min(cap, sum(weights[5]))}
        for u, row in enumerate(weights):
            if u == 5:
                continue
            choices = {
                bits: row[0] + sum(row[v] for v, bit in zip(thin, bits) if bit)
                for bits in product((0, 1), repeat=len(thin))
            }
            choices[(0,) * len(thin)] += max((row[v] for v in thick), default=0)
            nxt = {}
            for counts, score in dp.items():
                for bits, value in choices.items():
                    new = tuple(a + b for a, b in zip(counts, bits))
                    if all(a <= 2 for a in new):
                        nxt[new] = max(nxt.get(new, 0), score + min(cap, value))
            dp = nxt
        best = max(best, max(dp.values()))
    return best


def correlated_prefixes():
    """Reuse one seed for two evaluations at different field sizes."""
    mul32, mul4 = Field(5, 0x25).mul, Field(2, 0x7).mul
    scores = []
    for i in range(3):
        weights = [[0] * 4 for _ in range(32)]
        total = 0
        for a, b in product(range(32), repeat=2):
            # The longer prefix reveals (a,b). Conditional masses are
            # correlated with it, and a=0 has double the usual weight.
            u = a ^ mul32(i, b)
            mass = [0] * 4
            for c, d in product(range(4), repeat=2):
                v = c ^ mul4(i, d)
                mass[v] += 4 * (1 + (a == 0)) * (1 + ((c, d) == (a % 4, b % 4)))
            ref = sum(mass)
            total += ref
            assert ref % 4 == 0 and max(mass) > ref // 4
            retained = [min(x, ref // 4) for x in mass]
            # Reconditioning here would invalidate the very same cap.
            assert max(retained) * 4 > sum(retained)
            for v in range(4):
                weights[u][v] += retained[v]
        # For any fixed hit mask, first impose the cap on each (a,b,v),
        # then on each u. These nested caps give the exact LP optimum over
        # all subprobabilities dominated by the initial law.
        assert total % 32 == 0
        score = Fraction(corner_free_optimum(weights, total // 32), total)
        assert score <= Fraction(2 * 4 + 1, 32) + Fraction(2, 4)
        scores.append(score)
    assert scores == [Fraction(95, 187), Fraction(1107, 2176), Fraction(18233, 35904)]
    print("Corner-free optima with correlated blocks and shared seed:",
          ", ".join(map(str, scores)), "<= 25/32.")


def tower_interpolation():
    """Test Q=4 < H=16 < q=256 < q^2=65536, with m_*=2 and m=4."""
    field = Field(16, 0x1100B)
    mul, power = field.mul, field.power
    Q, H, L = (field.subfield(size) for size in (4, 16, 256))
    theta = field.exp[1]
    assert theta not in L

    def dot(x, y):
        return mul(x[0], y[0]) ^ mul(x[1], y[1])

    def act(matrix, x):
        return tuple(dot(row, x) for row in matrix)

    def add(x, y):
        return tuple(a ^ b for a, b in zip(x, y))

    def basis_and_dual(large, small):
        basis = (1, large[2])
        dual = []
        for j in range(2):
            candidates = []
            for x in large:
                products = [mul(a, x) for a in basis]
                if all(v ^ power(v, len(small)) == int(i == j)
                       for i, v in enumerate(products)):
                    candidates.append(x)
            assert len(candidates) == 1
            dual.append(candidates[0])
        return basis, dual

    basis, dual = basis_and_dual(H, Q)
    a, a_star = basis_and_dual(L, H)
    vectors = list(product(Q, repeat=4))
    F0 = {v: (dot(v[:2], basis), dot(v[2:], basis)) for v in vectors}
    G0 = {v: (dot(v[:2], dual), dot(v[2:], dual)) for v in vectors}
    unpack = {w: v for v, w in F0.items()}
    assert len(unpack) == len(set(G0.values())) == 256
    for p, y in product(vectors, repeat=2):
        h = dot(F0[p], G0[y])
        assert h ^ power(h, 4) == dot(p[:2], y[:2]) ^ dot(p[2:], y[2:])

    def conjugates(row):
        return (row, tuple(power(x, 16) for x in row))

    R = conjugates(a)
    R_inv = tuple(zip(*conjugates(a_star)))
    D = conjugates(tuple(mul(theta, x) for x in a_star))
    B_theta = tuple(tuple(dot(row, col) for col in zip(*D)) for row in R_inv)
    assert B_theta[0][1] == B_theta[1][0]

    def evaluate(coefficients, z):
        result = 0
        for c in reversed(coefficients):
            result = mul(result, z) ^ c
        return result

    expansion = {evaluate(c, theta): c for c in product(H, repeat=4)}
    assert len(expansion) == 65536
    matrices = {z: tuple(tuple(evaluate(expansion[b], z) for b in row)
                         for row in B_theta) for z in H}
    unit = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    for matrix in matrices.values():
        columns = [unpack[act(matrix, G0[e])] for e in unit]
        assert all(columns[i][j] == columns[j][i] for i, j in product(range(4), repeat=2))

    t_inv = power(Q[2], -1)
    shifts = {}
    seen = set()
    for y in vectors:
        f = (mul(y[0], y[1]), y[3], y[2] ^ 1, y[0])
        yp = tuple(mul(t_inv, h) for h in G0[y])
        shifts[y] = [add(f, unpack[act(matrix, yp)]) for matrix in matrices.values()]
        for p in vectors:
            pp = F0[add(p, f)]
            Z = dot(a, pp) ^ mul(theta, dot(a_star, yp))
            assert act(R, add(pp, act(B_theta, yp))) == (Z, power(Z, 16))
            seen.add(Z)
    assert len(seen) == 65536

    # At each z take a singleton list equal to one target's projection.
    # For j0=1, its transformed first coordinate has degree at most 3.
    # More than three hits force equality at theta, hence the same input.
    target_y, target_p = vectors[127], vectors[37]
    lists = [add(target_p, shift) for shift in shifts[target_y]]
    hits = Counter((y, add(label, shift)) for y in vectors
                   for label, shift in zip(lists, shifts[y]))
    heavy = {key: count for key, count in hits.items() if count > 3}
    assert heavy == {(target_y, target_p): 16}
    print("Trace duality and interpolation: 65536 distinct encodings,",
          "16 symmetric matrices, one input with >3 hits.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    conditional_evaluations()
    correlated_prefixes()
    tower_interpolation()
