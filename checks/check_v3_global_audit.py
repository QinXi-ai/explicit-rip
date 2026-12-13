"""Exact finite checks for V3_GLOBAL_AUDIT.md. Run with Python 3 and NumPy.

All transforms omit their positive normalizing constants. The basis inner
products are multiplied by q**3 and the pulled-back projections by q.
The tests concern the underlying identities only, at small field sizes.
"""

from dataclasses import dataclass

import numpy as np
from numpy.testing import assert_array_equal


# 0, 1, z, z+1 in F_2[z]/(z^2+z+1). Addition is bitwise XOR.
MUL = np.array(
    [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]],
    dtype=np.int64,
)
SQUARE = np.diag(MUL)  # Also square root and, for nonzero inputs, inverse.
CHI = np.array([1, 1, -1, -1], dtype=np.int64)  # (-1)^Tr


class Space:
    """Encode the coordinates in F_4^m as digits, least significant first."""

    def __init__(self, m):
        self.q = 4**m
        self.code = 4 ** np.arange(m, dtype=np.int64)
        self.ids = np.arange(self.q, dtype=np.int64)
        self.coords = (self.ids[:, None] // self.code) % 4
        v = self.coords
        self.dot = np.bitwise_xor.reduce(MUL[v[:, None, :], v[None, :, :]], axis=2)
        self.scale = MUL[np.arange(4)[:, None, None], v[None, :, :]] @ self.code

    def actions(self, matrices):
        """Return encodings of B(x)v, indexed by x and v."""
        terms = MUL[matrices[:, None, :, :], self.coords[None, :, None, :]]
        return np.bitwise_xor.reduce(terms, axis=3) @ self.code


def check_cross():
    rng = np.random.Generator(np.random.PCG64(612))
    space = Space(2)
    q, dot, scale = space.q, space.dot, space.scale
    matrices = rng.integers(0, 4, (4, q, 2, 2), dtype=np.int64)
    matrices[:, :, 0, 1] = matrices[:, :, 1, 0]
    bv = np.array([space.actions(batch) for batch in matrices])

    def trace_shift(a, t):
        diag = np.diagonal(matrices[a], axis1=1, axis2=2)
        return SQUARE[MUL[t, diag]] @ space.code

    # Build the phase at every row from the original basis formula.
    v1, v2, v3 = np.indices((q, q, q)).reshape(3, -1)
    common = [
        MUL[SQUARE[a], dot[v1, v2]]
        ^ MUL[a, dot[v2, v3]]
        ^ dot[space.ids[:, None], v2]
        ^ dot[v1, bv[a][:, v3]]
        for a in range(4)
    ]

    def columns(a, t, p, x, z):
        x1 = p ^ scale[t, z]
        return CHI[common[a][x] ^ dot[x1[:, None], v1] ^ dot[z[:, None], v3]]

    tested = nonzero = 0
    for a in range(4):
        for g in range(4):
            if a == g:
                continue
            t = a ^ g
            inv = SQUARE[t]
            x, y = np.indices((q, q)).reshape(2, -1)
            z, w, p_left = rng.integers(0, q, (3, len(x)), dtype=np.int64)
            e_left = trace_shift(a, t)[x]
            e_right = trace_shift(g, t)[y]
            e = e_left ^ e_right
            p0 = p_left ^ e_left ^ scale[inv, bv[a, x, x ^ y]]
            matched = p0 ^ e_right ^ scale[inv, bv[g, y, x ^ y]]
            left_label = p_left ^ e ^ scale[inv, bv[a, x, x] ^ bv[g, y, x]]
            left = columns(a, t, p_left, x, z)
            # For every (X,y), include a match, a mismatch and a random line.
            for offset in (
                np.zeros_like(x),
                rng.integers(1, q, len(x), dtype=np.int64),
                rng.integers(0, q, len(x), dtype=np.int64),
            ):
                p_right = matched ^ offset
                right = columns(g, t, p_right, y, w)
                actual = np.sum(left * right, axis=1)
                sign = CHI[MUL[inv, dot[z ^ w, x ^ y]]]
                assert_array_equal(actual, q**2 * sign * (offset == 0))
                right_label = p_right ^ scale[inv, bv[a, x, y] ^ bv[g, y, y]]
                assert_array_equal(left_label ^ right_label, offset)
                swapped = p_left ^ scale[inv, bv[g, y, x] ^ bv[a, x, x]]
                assert_array_equal(left_label ^ e, swapped)
                tested += len(x)
                nonzero += np.count_nonzero(actual)
    assert_array_equal([tested, nonzero], [9216, 3268])
    print(f"GF(4)^2 cross entries verified {tested}, nonzero {nonzero}")


@dataclass
class Projection:
    # For each point, at most four shifts in its direction are possible.
    weight: np.ndarray
    target: np.ndarray

    def apply(self, vector):
        return np.sum(self.weight * vector[self.target], axis=1)


def commutator_count(left, right):
    """Count unequal coefficients of the products over all ordered points."""
    count = 0
    for i in range(4):
        for j in range(4):
            # The distinct direction spaces intersect only at zero. Thus
            # every pair of shifts gives a different endpoint at each row.
            assert_array_equal(
                right.target[left.target[:, i], j], left.target[right.target[:, j], i]
            )
            lr = left.weight[:, i] * right.weight[left.target[:, i], j]
            rl = right.weight[:, j] * left.weight[right.target[:, j], i]
            count += np.count_nonzero(lr - rl)
    return count


def check_projections():
    rng = np.random.Generator(np.random.PCG64(612))
    space = Space(3)
    q, dot, scale = space.q, space.dot, space.scale
    g = 3

    def subspace(a):
        generator = [1, SQUARE[a], SQUARE[SQUARE[a]]]
        return MUL[np.arange(4)[:, None], generator] @ space.code

    u_batch = (subspace(1)[:, None] ^ subspace(2)[None, :]).ravel()
    coset = (space.ids[:, None] ^ u_batch[None, :]).min(axis=1)
    x1, w = np.indices((q, q)).reshape(2, -1)

    def projection(a, y, lists):
        t = a ^ g
        p = x1 ^ scale[t, w]
        u = subspace(a)
        restriction = dot[space.ids, u[1]]
        mask = lists[:, restriction]
        walsh = CHI[MUL[SQUARE[t], dot[:, space.ids ^ y]]]
        kernel = mask @ walsh.T
        # Check the line formula against literal Fourier conjugation.
        assert_array_equal(
            (walsh * mask[0][None, :]) @ walsh.T,
            kernel[0, space.ids[:, None] ^ space.ids[None, :]],
        )
        assert_array_equal(kernel[:, np.setdiff1d(space.ids, u)], 0)
        phase = CHI[MUL[SQUARE[t], dot[u, y]]]
        translated = (mask @ CHI[MUL[SQUARE[t], dot[u]]].T) * phase[None, :]
        assert_array_equal(translated, kernel[:, u])
        weight = kernel[p[:, None], u[None, :]]
        target = (x1[:, None] ^ scale[t, u][None, :]) * q + (w[:, None] ^ u[None, :])
        for k in range(4):
            product = sum(weight[:, i] * weight[target[:, i], i ^ k] for i in range(4))
            assert_array_equal(product, q * weight[:, k])
        return Projection(weight, target)

    checked = extended = raw = 0
    for y in (0, 1, 7, 23, 31, 42, 52, 63):
        for _ in range(3):
            lists = rng.integers(0, 2, (2, q, 4), dtype=np.int64)
            extended += commutator_count(
                projection(1, y, lists[0, coset]), projection(2, y, lists[1, coset])
            )
            raw += commutator_count(projection(1, y, lists[0]), projection(2, y, lists[1]))
            checked += q * q * 16
    assert_array_equal([checked, extended, raw], [1572864, 0, 783380])
    print(
        f"GF(4)^3 coefficients per control {checked}, nonzero commutator coefficients "
        f"with cosets {extended}, with raw labels {raw}"
    )

    # An exact obstruction at y=0 for a test limited to the single line p'=0.
    all_lines = np.zeros((q, 4), dtype=np.int64)
    all_lines[:, 0] = 1
    one_line = np.zeros_like(all_lines)
    one_line[0, 0] = 1
    left = projection(1, 0, all_lines)
    right = projection(2, 0, one_line)
    delta = np.zeros(q * q, dtype=np.int64)
    delta[0] = 1
    points = left.target[0, 1:]
    assert_array_equal(left.apply(right.apply(delta))[points], (q // 4) ** 2)
    assert_array_equal(right.apply(left.apply(delta))[points], 0)
    assert_array_equal(commutator_count(left, projection(2, 0, one_line[coset])), 0)
    print("Single-line control verified. At each nonzero shift the products give 1/16 and 0.")


if __name__ == "__main__":
    check_cross()
    check_projections()
