"""Small exact checks for the frame and bit access appendices. Standard library only.

The algebra is tested on reduced dimensions. None of these finite checks
establishes the asymptotic claims or the modulation and color estimates.
"""
from collections import Counter
from itertools import product


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def walsh_envelope():
    """Verify all supporting linear forms and all sign flips for J=2, K=4."""
    k, n = 4, 8
    h = [[(-1) ** ((i & j).bit_count()) for j in range(k)] for i in range(k)]
    cube = list(product((-1, 1), repeat=n))
    trials = 0
    for f in product((-1, 0, 1), repeat=k):
        if not any(f):
            continue
        squared, gradients = [], []
        for eps in cube:
            # The top k coordinates determine a maximizing set. Break ties
            # by index. If its integer energy is A, then F^2=A/(k*|supp f|).
            y = [sum(h[i][j] * f[i] * eps[b + i] for i in range(k))
                 for b in (0, k) for j in range(k)]
            keep = set(sorted(range(n), key=lambda j: -abs(y[j]))[:k])
            a = sum(y[j] ** 2 for j in keep)
            z = [f[i] * sum(h[i][j] * y[b + j] for j in range(k) if b + j in keep)
                 for b in (0, k) for i in range(k)]
            # The true supporting vector is z/sqrt(k*|supp f|*A).
            assert a > 0 and dot(z, eps) == a and dot(z, z) <= k * a
            squared.append(a)
            gradients.append(z)
        for code, (eps, a, z) in enumerate(zip(cube, squared, gradients, strict=True)):
            for i in range(n):
                other = code ^ (1 << (n - i - 1))
                assert max(0, a - 2 * eps[i] * z[i]) ** 2 <= a * squared[other]
                trials += 1
    print(f"Supporting forms on {trials // n} array/support pairs, {trials} directed flips")


def convolve(first, second):
    out = Counter()
    for (a, e), na in first.items():
        for (b, f), nb in second.items():
            out[a + b, e + f] += na * nb
    return out


def conditional_histograms():
    """Check every partial assignment for N=2, L=3, r=1, including zero weights."""
    y = ((1, 1, -1), (1, -1, 1))
    x, u, v = (0, 4, -7), (5, -2, 0), (-4, 0, 7)
    rows, cols = range(2), range(3)
    complete = list(product((-1, 1), repeat=6))
    patterns = [(cols, cols), ((2, 0), (1, 2)), ((0,), cols), (cols, (0,))]
    gram = {z: sum(dot(z[3*t:3*t+3], x) ** 2 for t in rows) for z in complete}
    trials = 0
    for left, right in patterns:
        # Independent oracle. Fix every sign, then enumerate whole masks.
        exact = {}
        for z in complete:
            entries = [u[i] * v[j] * sum(z[3*t+i] * y[t][j] for t in rows)
                       for i in left for j in right]
            exact[z] = Counter((dot(entries, bits), sum(bits))
                               for bits in product((0, 1), repeat=len(entries)))
        for partial in product((-1, 0, 1), repeat=6):
            completions = [z for z in complete if all(
                p == 0 or p == w for p, w in zip(partial, z, strict=True))]
            # Row recursion for Gram scores, including multiplicities at zero.
            if left == right == cols:
                distribution = Counter({(0, 0): 1})
                for t in rows:
                    scores = Counter({(0, 0): 1})
                    for i in cols:
                        p = partial[3*t+i]
                        scores = convolve(scores, Counter((x[i]*s, 0)
                                             for s in ((p,) if p else (-1, 1))))
                    squares = Counter()
                    for (a, _), count in scores.items():
                        squares[a*a, 0] += count
                    distribution = convolve(distribution, squares)
                assert distribution == Counter((gram[z], 0) for z in completions)
            outside = sum(p == 0 and i % 3 not in left for i, p in enumerate(partial))
            result = Counter({(0, 0): 1 << outside})
            for i in left:
                block = Counter()
                for bits in product((0, 1), repeat=len(right)):
                    current = Counter({(0, sum(bits)): 1})
                    for t in rows:
                        w = u[i] * dot([y[t][j]*v[j] for j in right], bits)
                        p = partial[3*t+i]
                        current = convolve(current, Counter((s*w, 0)
                                               for s in ((p,) if p else (-1, 1))))
                    block.update(current)
                result = convolve(result, block)
            oracle = Counter()
            for z in completions:
                oracle.update(exact[z])
            assert result == oracle
            assert sum(result.values()) == 1 << (partial.count(0) + len(entries))
            trials += 1
    print(f"Exact Gram histograms {3**6}, joint score/edge histograms {trials}")


def reduce_binary(value, basis):
    for row in basis:
        value = min(value, value ^ row)
    return value


def fixed_space(s, degree, modulus):
    """Binary elimination of Frobenius^degree minus identity in a polynomial basis."""
    kernel, pivots = [], {}
    for i in range(s):
        v = 1 << i
        image = power(v, 1 << degree, modulus) ^ v
        while image and image.bit_length() in pivots:
            a, b = pivots[image.bit_length()]
            image, v = image ^ a, v ^ b
        if image:
            pivots[image.bit_length()] = image, v
        else:
            kernel.append(v)
    assert len(kernel) == degree
    return kernel


def power(x, n, modulus):
    def multiply(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            a <<= 1
            if a.bit_length() == modulus.bit_length():
                a ^= modulus
            b >>= 1
        return c

    y = 1
    while n:
        if n & 1:
            y = multiply(y, x)
        x = multiply(x, x)
        n >>= 1
    return y


def irreducible(s):
    """Small independent test fixtures via polynomial gcd. No asymptotic claim."""
    def gcd(a, b):
        while b:
            while a.bit_length() >= b.bit_length():
                a ^= b << (a.bit_length() - b.bit_length())
            a, b = b, a
        return a

    for f in range((1 << s) + 1, 1 << (s + 1), 2):
        if all(gcd(f, power(2, 1 << i, f) ^ 2) == 1 for i in range(1, s//2 + 1)):
            return f
    raise AssertionError("no irreducible polynomial")


def greedy_generator(s, modulus):
    """Minimize the exact conditional sum, retaining repeated subfield overlaps."""
    primes = [p for p in range(2, s + 1) if s % p == 0
              and all(p % q for q in range(2, p))]
    forbidden = [fixed_space(s, s//p, modulus) for p in primes]
    old = sum(1 << len(space) for space in forbidden)
    assert old < 1 << s
    theta = 0
    for depth in range(1, s + 1):
        # Lower bits are prescribed. Count intersections by projected rank.
        counts = [0, 0]
        for space in forbidden:
            basis = []
            for v in space:
                row = reduce_binary(v % (1 << depth), basis)
                if row:
                    basis = sorted(basis + [row], reverse=True)
            for bit in range(2):
                if not reduce_binary(theta | (bit << (depth-1)), basis):
                    counts[bit] += 1 << (len(space) - len(basis))
        assert sum(counts) == old
        bit = int(counts[1] < counts[0])
        theta |= bit << (depth-1)
        old = counts[bit]
    assert old == 0
    assert all(power(theta, 1 << i, modulus) != theta for i in range(1, s))
    assert power(theta, 1 << s, modulus) == theta


def field_access():
    """Check quadratic traces, odd-prime lifts, Frobenius orbits and descent."""
    for h in range(1, 7):
        modulus = irreducible(2*h)
        basis = fixed_space(2*h, h, modulus)
        traces = []
        for a in basis:
            t = 0
            for j in range(h):
                t ^= power(a, 1 << j, modulus)
            traces.append(t)
        assert set(traces) <= {0, 1} and 1 in traces
        a = basis[traces.index(1)]
        roots = [x for x in range(1 << (2*h)) if power(x, 2, modulus) ^ x == a]
        assert len(roots) == 2
        assert all(power(x, 1 << h, modulus) == x ^ 1 for x in roots)
    lifts = 0
    for h, r in [(1, 3), (2, 3), (3, 3), (6, 3), (1, 5), (2, 5), (1, 7)]:
        a = h
        while (1 << a) % r != 1:
            a += h
        s = a*r
        modulus = irreducible(s)
        fixed_space(s, h*r, modulus)
        greedy_generator(s, modulus)
        # Enumerate only the small intermediate field for a root-chain oracle.
        sub = [0]
        for v in fixed_space(s, a, modulus):
            sub += [w ^ v for w in sub]
        powers = {power(w, r, modulus): w for w in sub}
        root = next(w for w in sub if w != 1 and power(w, r, modulus) == 1)
        order = r
        while root in powers:
            root = powers[root]
            order *= r
            lifts += 1
            assert power(root, order, modulus) == 1
            assert power(root, order//r, modulus) != 1
        # Derive the orbit on a formal root b using b^r=root.
        orbit = [power(root, ((1 << (a*j))-1)//r, modulus) for j in range(r+1)]
        assert orbit[r] == orbit[0] == 1 and len(set(orbit[:r])) == r
    assert lifts > 0
    print(f"Six quadratic and seven odd-prime towers, {lifts} root lifts, seven full-degree tests")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    walsh_envelope()
    conditional_histograms()
    field_access()
