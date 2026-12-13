"""Verify the polynomial certificate and margins in SHARP_LINE_SUPPORT.md.

Run with Python 3.10 or newer. All checks use integers or exact fractions.
The polynomial identity is checked in each monomial type of weight six.
The finite sign examples at the end are additional sanity checks only.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod


def partitions(n, largest=None):
    if not n:
        yield ()
        return
    for first in range(min(n, largest or n), 0, -1):
        for tail in partitions(n - first, first):
            yield (first,) + tail


def multinomial(exponents):
    return factorial(sum(exponents)) // prod(factorial(k) for k in exponents)


def square_coefficients():
    # P(S,W) = sum_j p[j] W^(3-j) S^(2j).
    p = (160, -120, 22, -1)
    c = [0] * 7
    for i, x in enumerate(p):
        for j, y in enumerate(p):
            c[i + j] += x * y
    assert c == [25600, -38400, 21440, -5600, 724, -44, 1]
    return c


def defect_coefficient(lam, c):
    # On averaging over independent signs, the powers of every a_i in
    # S^(2j) are even. Write them as 2*alpha and let W supply the rest.
    value = 12800 * multinomial(lam)
    for alpha in product(*(range(k + 1) for k in lam)):
        rest = tuple(k - a for k, a in zip(lam, alpha))
        even = tuple(2 * a for a in alpha)
        value -= c[sum(alpha)] * multinomial(rest) * multinomial(even)
    return value


def sum_of_squares_coefficient(lam):
    # Coefficient of w^lam in sum_i w_i^2 (sum_j w_j^2 - 2*w_i^2)^2.
    answer = 0
    for i, j, k in product(range(len(lam)), repeat=3):
        counts = Counter((i, j, k))
        powers = tuple(2 * counts[h] for h in range(len(lam)))
        if powers == lam:
            answer += (-1 if i == j else 1) * (-1 if i == k else 1)
    return answer


def verify_certificate(c):
    residual = {
        (4, 1, 1): 64374,
        (3, 2, 1): 98684,
        (3, 1, 1, 1): 112488,
        (2, 2, 2): 173196,
        (2, 2, 1, 1): 88900,
        (2, 1, 1, 1, 1): 297240,
        (1, 1, 1, 1, 1, 1): 320400,
    }
    pair_terms = {
        (5, 1): 20238,
        (4, 2): -20238 + 20254,
        (3, 3): -2 * 20254,
    }
    types = list(partitions(6))
    assert len(types) == 11
    assert {lam for lam in types if len(lam) >= 3} == residual.keys()
    for lam in types:
        left = defect_coefficient(lam, c)
        right = 9079 * sum_of_squares_coefficient(lam)
        right += pair_terms.get(lam, 0) + residual.get(lam, 0)
        assert left == right, (lam, left, right)
        if len(lam) >= 3:
            assert residual[lam] >= 400 * multinomial(lam)
    print("Certificate verified for all 11 partitions of 6.")


def verify_margins(c):
    eta_budget = Fraction(1, 100_000)
    # The cubic bias in the current paper is T^(-118) eventually.
    assert 2 ** (118 - 6) > 10**5
    assert 12 <= 224 and 3 * 224 < 2 * 3200
    error_factor = sum(abs(x) for x in c[1:])
    assert error_factor == 66209
    tau = Fraction(1, 10)
    gap = Fraction(1, 10_000)
    defect = 400 * tau**2 - error_factor * eta_budget
    assert defect / 25600 > gap

    error = Fraction(1, 100)
    assert 2 * eta_budget <= error
    assert (1 + error) * tau / (1 - tau) < Fraction(1, 8)
    assert (1 - error) ** 2 / (3 + error) > Fraction(3, 10)
    near_pair = (Fraction(7, 8) + Fraction(3, 10)) / 2
    assert near_pair == Fraction(47, 80) > Fraction(1, 2) + gap
    print("Bias budget, conditional moments, and the 1/10000 gap verified.")


def verify_small_sign_examples():
    # Exact independence when T=4. When T=16, the single parity constraint
    # makes the law 15-wise independent, but not jointly independent.
    t = 4
    signs = list(product((-1, 1), repeat=t))
    checked = 0
    for a in product(range(-2, 3), repeat=t):
        if not any(a):
            continue
        nonzero = sum(bool(sum(x * y for x, y in zip(a, row))) for row in signs)
        magnitudes = [abs(x) for x in a if x != 0]
        tied_pair = len(magnitudes) == 2 and magnitudes[0] == magnitudes[1]
        assert 2 * nonzero >= len(signs)
        assert (2 * nonzero == len(signs)) == tied_pair
        checked += 1
    print(f"Full sign cube at T=4 checked on {checked} real vectors.")

    t = 16
    samples = 1 << (t - 1)
    # The last sign is the product of the other 15. Its binary character
    # label is therefore the XOR of the other 15 labels.
    labels = [1 << j for j in range(t - 1)] + [samples - 1]
    for size in range(1, 13):
        for subset in combinations(labels, size):
            label = 0
            for bit in subset:
                label ^= bit
            assert label
    vectors = [
        [(1, 0), (1, 0)] + [(0, 0)] * 14,
        [(3, 4), (-3, -4)] + [(0, 0)] * 14,
        [(1000, 0), (1000, 0), (0, 1)] + [(0, 0)] * 13,
        [(1000, 0), (999, 0)] + [(0, 0)] * 14,
        [(1, 0)] * 16,
    ]
    counts = [0] * len(vectors)
    for bits in range(samples):
        row = [1 - 2 * ((bits & label).bit_count() % 2) for label in labels]
        for index, v in enumerate(vectors):
            real = sum(x * e for (x, _), e in zip(v, row))
            imag = sum(y * e for (_, y), e in zip(v, row))
            counts[index] += bool(real or imag)
    assert counts[:2] == [samples // 2] * 2
    assert all(10_000 * c >= 5001 * samples for c in counts[2:])
    print(f"Even-parity law at T=16 checked, nonzero counts {counts}/{samples}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active.")
    coefficients = square_coefficients()
    verify_certificate(coefficients)
    verify_margins(coefficients)
    verify_small_sign_examples()
