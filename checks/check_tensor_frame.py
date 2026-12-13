"""Finite checks for GLOBAL_STRENGTH.md. No claim about asymptotic constants."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

import numpy as np


RNG = np.random.default_rng(20261212)
SIGNS = (-1, 1)
TOL = 2e-10


def same(a, b):
    np.testing.assert_allclose(a, b, atol=TOL, rtol=TOL)


def random_vector(shape):
    return RNG.normal(size=shape) + 1j * RNG.normal(size=shape)


def unitary(n):
    return np.linalg.qr(random_vector((n, n)))[0]


def completions(partial):
    """Entries equal to zero denote free signs."""
    free = partial == 0
    for vals in product(SIGNS, repeat=int(free.sum())):
        z = partial.copy()
        z[free] = vals
        yield z


def linear_histogram(partial, weights):
    counts = Counter({int((partial * weights).sum()): 1})
    for weight in weights[partial == 0]:
        new = Counter()
        for b, n in counts.items():
            new[b + int(weight)] += n
            new[b - int(weight)] += n
        counts = new
    return counts


def gram_histogram(partial, x):
    """Histogram of the unnormalized squared length of Zx."""
    counts = Counter({0: 1})
    for row in partial:
        scores = linear_histogram(row, x)
        new = Counter()
        for a, n in counts.items():
            for b, k in scores.items():
                new[a + b*b] += n*k
        counts = new
    return counts


def cross_histogram(partial, y, u, v, left, right):
    """Joint histogram of the raw bilinear score and the edge count."""
    unused = list(set(range(partial.shape[1])) - set(left))
    multiplicity = 1 << int((partial[:, unused] == 0).sum())
    counts = Counter({(0, 0): multiplicity})
    for i in left:
        block = Counter()
        for bits in product((0, 1), repeat=len(right)):
            w = np.einsum("njb,jb,j->n", y[:, right], v[list(right)], bits)
            for score, k in linear_histogram(partial[:, i], np.outer(w, u[i])).items():
                block[score, sum(bits)] += k
        new = Counter()
        for (a, edges), n in counts.items():
            for (b, more), k in block.items():
                new[a+b, edges+more] += n*k
        counts = new
    return counts


def check_histograms():
    supports = ((0,), (1,), (0, 1))
    cases = 0
    for r in (1, 2):
        y = RNG.choice(SIGNS, size=(2, 2, r))
        x, u, v = RNG.integers(-4, 5, size=(3, 2, r))
        if r == 1:
            # Every partial choice, including no fixed signs and all fixed signs.
            y[:, :, 0] = [[1, 1], [1, -1]]
            x[:, 0], u[:, 0], v[:, 0] = [3, -2], [1, 2], [-3, 1]
            arrays = (np.array(z).reshape(2, 2, 1) for z in product((-1, 0, 1), repeat=4))
        else:
            arrays = [np.zeros_like(y)] + [
                RNG.choice([-1, 0, 0, 1], size=y.shape) for _ in range(25)
            ]
        for partial in arrays:
            raw = list(completions(partial))
            expected = Counter(int(np.sum((z.reshape(2, -1) @ x.ravel())**2)) for z in raw)
            assert gram_histogram(partial, x) == expected
            for left, right in product(supports, repeat=2):
                expected = Counter()
                for z in raw:
                    # Compute the entire block product independently of the row recursion.
                    scores = np.einsum("nir,ir,njs,js->ij", z, u, y, v)
                    scores = scores[np.ix_(left, right)].ravel()
                    for bits in product((0, 1), repeat=len(scores)):
                        expected[int(scores @ bits), sum(bits)] += 1
                counts = cross_histogram(partial, y, u, v, left, right)
                assert counts == expected
                assert sum(counts.values()) == len(raw) * 2**(len(left)*len(right))
            cases += 1
    print(f"Exact Gram histograms {cases}, score/edge histograms {9*cases}")


def check_conditional_construction():
    """Choose all eight signs for a tiny pair of finite simultaneous tests."""
    y = np.array([[1, 1], [1, -1], [1, 1], [1, -1]])[:, :, None]
    z = np.zeros_like(y)
    x = np.ones((2, 1), dtype=int)

    def risk():
        gram = gram_histogram(z, x)
        scores = cross_histogram(z, y, x, x, (0, 1), (0, 1))
        # The Gram test is | ||Zx||^2/N - 2 | <= 1 for raw Z. The cross
        # test uses C=4/5, N=4, p=q=2, r=1 and ell=2 in (6).
        bad = sum(n for value, n in gram.items() if abs(value-8) > 4)
        bad += sum(n for (value, e), n in scores.items()
                   if 25*value**2 > 16*4*e*(4+2*e))
        return Fraction(bad, 1 << int((z == 0).sum()))

    initial = risk()
    assert 0 < initial < 1
    for index in np.ndindex(z.shape):
        old = risk()
        choices = []
        for sign in SIGNS:
            z[index] = sign
            choices.append((risk(), sign))
        assert sum(x[0] for x in choices) == 2*old
        z[index] = min(choices)[1]
        assert risk() <= old
    assert risk() == 0
    same(np.abs(z), 1)
    assert abs(int(np.sum((z[:, :, 0] @ x)**2))-8) <= 4
    for bits in product((0, 1), repeat=4):
        score = (z[:, :, 0].T @ y[:, :, 0]).ravel() @ bits
        assert 25*int(score)**2 <= 16*4*sum(bits)*(4+2*sum(bits))
    print(f"Conditional construction risk {initial} to zero in {z.size} sign choices")


def walsh(k):
    z = np.array([[1.]])
    while len(z) < k:
        z = np.block([[z, z], [z, -z]])
    assert len(z) == k
    return z / np.sqrt(k)


def scalar_columns(h, batches, slots):
    polynomial = {4: 0b111, 8: 0b1011, 16: 0b10011}[h]

    def multiply(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & h:
                a ^= polynomial
        return out

    def trace(a):
        out = 0
        for _ in range(h.bit_length()-1):
            out ^= a
            a = multiply(a, a)
        assert out in (0, 1)
        return out

    values = np.empty((batches, slots, h))
    # Use a nontrivial cubic for the second batch also over GF(4).
    slopes = (0, 2, 1, 3)[:batches]
    for i, j, x in product(range(batches), range(slots), range(h)):
        cube = multiply(x, multiply(x, x))
        phase = multiply(slopes[i], cube) ^ multiply(j, x)
        values[i, j, x] = (-1)**trace(phase) / np.sqrt(h)
    for i in range(batches):
        same(values[i] @ values[i].T, np.eye(slots))
        for a in range(i):
            assert np.abs(values[i] @ values[a].T).max() <= 2/np.sqrt(h) + TOL
    return values


@dataclass
class Group:
    b: np.ndarray     # scalar column
    S: np.ndarray     # first seed, row, remaining first-seed columns
    C: np.ndarray     # second seed, row, remaining second-seed columns

    @property
    def projections(self):
        return self.S @ self.S.transpose(0, 2, 1)

    @property
    def second(self):
        return np.hstack(self.C)

    def matrix(self):
        return np.hstack([np.kron(self.b[:, None], np.kron(s, c))
                          for s in self.S for c in self.C])


def make_batches(j, k, h, r):
    scalars = scalar_columns(h, j, j)
    w = walsh(k)
    flips = RNG.choice(SIGNS, size=(j, k))
    if k == 4:
        flips[:2] = [[1, 1, 1, 1], [1, 1, 1, -1]]
    batches = []
    for i in range(j):
        groups = []
        for a in range(j):
            embeddings = []
            for s in range(k):
                part = np.ones((1, 1))
                for b in range(j):
                    part = np.kron(part, (flips[a]*w[:, s])[:, None] if i == b else w)
                embeddings.append(part)
            # A single sign flip gives a known, nonzero Gram defect.
            c = walsh(8)[RNG.permutation(8), :2*r] * RNG.choice(SIGNS, size=(8, 1))
            c[RNG.integers(8), RNG.integers(2*r)] *= -1
            g = Group(scalars[i, a], np.stack(embeddings), np.stack(np.hsplit(c, 2)))
            same(np.hstack(g.S).T @ np.hstack(g.S), np.eye(k**j))
            same(g.projections.sum(axis=0), np.eye(k**j))
            same(np.linalg.norm(g.second.T @ g.second - np.eye(2*r), 2), np.sqrt(2*r-1)/4)
            assert np.linalg.norm(g.second, 2) <= 2
            groups.append(g)
        batches.append(groups)
    return batches


def check_full_frame():
    # Reduced dimensions exercise all three factors with more columns than rows.
    batches = make_batches(j=4, k=2, h=8, r=3)
    groups = [g for batch in batches for g in batch]
    frame = np.hstack([g.matrix() for g in groups])
    assert frame.shape == (1024, 1536)
    same(np.abs(frame), 1/np.sqrt(len(frame)))
    gram = frame.T @ frame
    same(gram.diagonal(), 1)
    width = frame.shape[1] // len(groups)
    for a, g in enumerate(groups):
        for b, y in enumerate(groups):
            block = gram[a*width:(a+1)*width, b*width:(b+1)*width]
            # Direct columns have order (s,tau,p,r), whereas the tensor has (s,p,tau,r).
            perm = np.arange(width).reshape(2, 8, 2, 3).transpose(0, 2, 1, 3).ravel()
            tensor = (g.b @ y.b) * np.kron(np.hstack(g.S).T @ np.hstack(y.S),
                                           g.second.T @ y.second)
            same(block, tensor[np.ix_(perm, perm)])
            if a == b:
                same(np.linalg.norm(block-np.eye(width), 2), np.sqrt(5)/4)
            elif a//4 == b//4:
                same(block, 0)
    print(f"Full sign frame {frame.shape}, within-batch Gram defect {np.sqrt(5)/4:.6f}")
    return batches


def finite_test_constant(g, y):
    """Certify (6) on every local mask by a spectral upper bound at this size."""
    l, n, r = g.C.shape
    ell = 1 + (l-1).bit_length()
    c = 0.
    for bits in product((0, 1), repeat=l*l):
        edges = sum(bits)
        if edges == 0:
            continue
        mask = np.array(bits).reshape(l, l)
        p = np.count_nonzero(mask.sum(axis=1))
        q = np.count_nonzero(mask.sum(axis=0))
        mat = (g.second.T @ y.second) * np.kron(mask, np.ones((r, r)))
        scale = np.sqrt(edges * ((p+q)*r + edges*ell) / n)
        c = max(c, np.linalg.norm(mat, 2) * np.sqrt(p*q) / scale)
    return c


def check_ordinary(g, y, exhaustive):
    k, _, p = g.S.shape
    l, n, r = g.C.shape
    t = 3
    dot = g.b @ y.b
    assert abs(dot) > 1e-8
    if exhaustive:
        assert k*l == 4
        index = np.arange(1 << 16, dtype=np.uint32)[:, None]
        masks = ((index >> np.arange(16)) & 1).reshape(-1, k, l, k, l).astype(np.int8)
    else:
        masks = RNG.integers(2, size=(30, k, l, k, l))
    u, v = random_vector((2, k, l, p, r, t))
    block = (g.matrix().T @ y.matrix()).reshape(k, l, p*r, k, l, p*r)
    direct = np.einsum("sixz,sixajy,ajyz->siaj", u.conj().reshape(k, l, p*r, t),
                       block, v.reshape(k, l, p*r, t))
    split = np.zeros_like(direct)
    left = np.zeros((k, l, k))
    right = np.zeros((k, k, l))
    cross = np.einsum("inb,jnc->ibjc", g.C, y.C)
    for s, a in product(range(k), repeat=2):
        P, Q = g.projections[s], y.projections[a]
        same(P @ Q, Q @ P)
        x = np.einsum("ab,ibcz->iacz", Q @ g.S[s], u[s])
        w = np.einsum("ab,jbcz->jacz", P @ y.S[a], v[a])
        split[s, :, a] = dot * np.einsum("iabz,ibjc,jacz->ij", x.conj(), cross, w)
        left[s, :, a] = (abs(x)**2).sum(axis=(1, 2, 3))
        right[s, a] = (abs(w)**2).sum(axis=(1, 2, 3))
    same(left.sum(axis=2), (abs(u)**2).sum(axis=(2, 3, 4)))
    same(right.sum(axis=0), (abs(v)**2).sum(axis=(2, 3, 4)))
    same(direct, split)
    val = masks.reshape(len(masks), -1) @ direct.ravel()
    via_split = masks.reshape(len(masks), -1) @ split.ravel()
    same(val, via_split)
    # Compare both actual degrees to their unions over the opposite first seed.
    ud = np.einsum("nsia,sia->n", masks.sum(axis=4), left)
    ve = np.einsum("nsaj,saj->n", masks.sum(axis=2), right)
    ud_union = np.einsum("nsi,si->n", masks.max(axis=3).sum(axis=3), left.sum(axis=2))
    ve_union = np.einsum("naj,aj->n", masks.max(axis=1).sum(axis=1), right.sum(axis=0))
    assert np.all(ud <= ud_union + TOL) and np.all(ve <= ve_union + TOL)
    # Use (4) for each factor, with list lengths L and at most L^2.
    c = finite_test_constant(g, y)
    ell = 1 + (l-1).bit_length()
    bound = abs(dot)*c*(np.sqrt((1+np.log(l))*(1+2*np.log(l))*r/n)
                         * (np.linalg.norm(u)*np.sqrt(ve) + np.linalg.norm(v)*np.sqrt(ud))
                         + np.sqrt(ell/n)*np.sqrt(ud*ve))
    assert np.all(abs(val) <= bound + TOL)
    print(f"Ordinary masks {len(masks)}, max decomposition error {max(abs(val-via_split)):.3g}")


def check_mixed(targets, y):
    k, dim, p = y.S.shape
    l, _, r = y.C.shape
    t = 5
    v = random_vector((k, l, p*r, t))
    bases = {(a, j): unitary(t) for a, j in product(range(k), range(l))}
    sums = np.zeros((k, l, t, dim, dim))
    lhs = rhs = 0.
    commutator = 0.
    recovered = 0
    for g in targets:
        cross = (g.matrix().T @ y.matrix()).reshape(k, l, p*r, k, l, p*r)
        merged = np.zeros((k, l, p*r, t), complex)
        direct = np.zeros_like(merged)
        cost = 0.
        for a, j in product(range(k), range(l)):
            W = bases[a, j]
            D = unitary(t)
            Z = np.diag(RNG.integers(2, size=t))
            flags = RNG.integers(2, size=(k, t))
            high = flags.sum(axis=0) > 1
            H = (W * high) @ W.conj().T
            commutator = max(commutator, np.linalg.norm(H @ Z - Z @ H))
            for s in range(k):
                F = (W * flags[s]) @ W.conj().T
                L = F @ (np.eye(t)-H)
                same(L, (W * (flags[s]*~high)) @ W.conj().T)
                same(L @ L, L)
                D1 = D @ F @ Z
                D2 = D @ F @ H @ Z - D @ L @ (np.eye(t)-Z) + D @ L
                same(D1, D2)
                recovered += 1
                signals = v[a, j] @ (D @ L).T
                direct[s] += np.einsum("ibc,cz->ibz", cross[s, :, :, a, j], signals)
                P = g.projections[s]
                sums[a, j] += (flags[s]*~high)[:, None, None] * P
                B = np.einsum("ab,bcz->acz", g.S[s].T @ y.S[a], signals.reshape(p, r, t))
                projected = np.einsum("ab,bcz->acz", P @ y.S[a], signals.reshape(p, r, t))
                same(np.linalg.norm(B), np.linalg.norm(projected))
                cost += np.linalg.norm(projected)**2
                C = np.einsum("inb,nc->ibc", g.C, y.C[j])
                merged[s] += (g.b @ y.b)*np.einsum("ibc,acz->iabz", C, B).reshape(l, p*r, t)
        same(direct, merged)
        bound = (g.b @ y.b)**2*np.linalg.norm(g.second, 2)**2*np.linalg.norm(y.second, 2)**2*cost
        assert np.linalg.norm(direct)**2 <= bound + TOL
        lhs += cost
    # Compare the whole batch to a separate common spectral basis for each source.
    for a, j in product(range(k), range(l)):
        z = (v[a, j] @ bases[a, j].conj()).reshape(p, r, t)
        for f in range(t):
            x = y.S[a] @ z[:, :, f]
            rhs += np.vdot(x, sums[a, j, f] @ x).real
    same(lhs, rhs)
    assert commutator > .05 and lhs > 0
    print(f"Mixed recoveries {recovered}, batch error {abs(lhs-rhs):.3g}, "
          f"noncommuting cut {commutator:.4f}")


def check_all_mixed_masks(g, y):
    """Enumerate every first-test mask with two spectral coordinates per class."""
    k, _, p = y.S.shape
    l, _, r = y.C.shape
    t = 2
    dot = g.b @ y.b
    assert k*k*l*t == 16 and abs(dot) > 1e-8
    v = random_vector((k, l, p*r, t))
    cross = (g.matrix().T @ y.matrix()).reshape(k, l, p*r, k, l, p*r)
    direct, merged, energy = [], [], []
    for a, j in product(range(k), range(l)):
        W, D = unitary(t), unitary(t)
        c = np.einsum("inb,nc->ibc", g.C, y.C[j])
        for s, f in product(range(k), range(t)):
            signals = v[a, j] @ (D @ np.outer(W[:, f], W[:, f].conj())).T
            out = np.zeros((k, l, p*r, t), complex)
            out[s] = np.einsum("ibc,cz->ibz", cross[s, :, :, a, j], signals)
            direct.append(out.ravel().copy())
            B = np.einsum("ab,bcz->acz", g.S[s].T @ y.S[a], signals.reshape(p, r, t))
            out[s] = dot * np.einsum("ibc,acz->iabz", c, B).reshape(l, p*r, t)
            merged.append(out.ravel())
            # The two spectral components in each (a,j,s) summand are orthogonal.
            energy.append(np.linalg.norm(B)**2)
    direct, merged = np.stack(direct), np.stack(merged)
    same(direct, merged)
    same(sum(energy), np.linalg.norm(v)**2)
    gram = (direct @ direct.conj().T).real
    masks = ((np.arange(1 << 16)[:, None] >> np.arange(16)) & 1).astype(float)
    squared = np.einsum("ni,ij,nj->n", masks, gram, masks)
    bound = (dot * np.linalg.norm(g.second, 2) * np.linalg.norm(y.second, 2))**2
    assert np.all(squared <= bound * (masks @ energy) + TOL)
    print(f"Mixed spectral masks {len(masks)}, maximum squared output {max(squared):.6f}")


def check_parameters():
    h, eta, minimum = Fraction(23, 20), Fraction(-1, 10), Fraction(56, 5)
    density = 2 + eta - h
    assert density == Fraction(3, 4)
    assert (1-h)/2 == Fraction(-3, 40)
    assert 2+(eta-h-3)/2 == Fraction(-1, 8)
    assert (density+eta/2)/minimum == Fraction(1, 16)
    assert eta/(2*minimum) == Fraction(-1, 224)
    assert 11 < minimum
    d = 3200
    assert (2*d+Fraction(77, 100))/(3*d+1) > Fraction(2, 3)+Fraction(1, 10**5)


if __name__ == "__main__":
    check_parameters()
    check_histograms()
    check_conditional_construction()
    batches = check_full_frame()
    for test_batches, exhaustive in [(batches, True), (make_batches(2, 4, 4, 2), False)]:
        source = test_batches[1][0]
        target = next(g for g in test_batches[0] if abs(g.b @ source.b) > 1e-8)
        check_ordinary(target, source, exhaustive)
        check_mixed(test_batches[0], source)
        if exhaustive:
            check_all_mixed_masks(target, source)
    print("All tensor-frame checks passed.")
