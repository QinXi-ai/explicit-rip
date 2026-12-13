"""Exact finite identity checks for the three-factor flat construction.

Run with Python >= 3.10 and NumPy. No local imports, randomness or file I/O.
Signs are unnormalised. Every full Gram entry computed below has denominator M.

This is a scaled algebra test, not an RIP bound or an asymptotic experiment.
Use J=2, V=GF(4)^2, b=2, and replace the long samplers by one slope step
per color. The small sign arrays are explicit choices, not a simulation of
conditional expectations. A nine-bit cubic supplies four GF(4) coefficients.
Here n=M and a scalar dependence supplies the auxiliary kernel. We do not
test the sampler, extractor or frame inequalities at these toy dimensions.
"""

from fractions import Fraction
from itertools import product
from typing import NamedTuple

import numpy as np


Q = K = L = T = h = 4
q, N, r = Q**2, 8, 2
R, T0 = K*r, h*K**2*N
M, n = T0*q**3*T, Q*K*L*R*q**3*T
CLASSES = tuple(product(range(Q), range(K), range(L)))
POINTS = np.indices((q, q, q)).reshape(3, -1)

# Polynomial basis 1, alpha with alpha^2=alpha+1. Pack vectors as 4*x+y.
MUL = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]])
INV = np.array([0, 1, 3, 2])  # also gives zero for a slope with zero denominator
SQRT = np.array([0, 1, 3, 2])
CHI = np.array([1, 1, -1, -1])
V = np.arange(q)
SCALE = 4*MUL[:, V//4] + MUL[:, V % 4]
DOT = MUL[V[:, None]//4, V//4] ^ MUL[V[:, None] % 4, V % 4]


def walsh(k):
    return np.array([[(-1)**(x & y).bit_count() for y in range(k)] for x in range(k)])


W4, W8 = walsh(4), walsh(8)


def mm(a, b):
    """Matrix product over GF(4), including leading batch axes."""
    return np.bitwise_xor.reduce(MUL[a[..., None], b[..., None, :, :]], axis=-2)


def color_tables():
    # U_a={(u,a^2 u)}. Pad the first restriction to (Y,0). The second
    # grid sees both coordinates of X, independently of the scalar.
    def slope(x, y, u, v):
        return MUL[y ^ u, INV[x ^ v]]

    # Specialise proof/interpolation.tex to H=Q. Write zeta^2=zeta+alpha,
    # theta^2=theta+alpha*zeta. In the basis (1,zeta) with trace dual
    # (zeta+1,1), R'^(-1)D' has entries theta^2, theta+alpha, zeta+1.
    # Replace theta by z and zeta by alpha^2*(z^2+z). In the second table
    # take F_0^(-1)=P, G_0=P^T so that both matrices act on the same V.
    first = np.array([[[MUL[z, z], z ^ 2], [z ^ 2, 1 ^ MUL[3, MUL[z, z] ^ z]]]
                      for z in range(Q)])
    P = np.array([[0, 1], [1, 1]])
    second = mm(mm(P, first), P.T)
    B = (first[:, None] ^ second).reshape(Q**2, 2, 2)
    assert np.array_equal(B, B.transpose(0, 2, 1)) and len(np.unique(B, axis=0)) == 16
    vec = np.array([V//4, V % 4])
    applied = np.array([4, 1]) @ mm(B, vec)
    diag = np.diagonal(B, axis1=1, axis2=2)
    roots = SQRT[MUL[np.arange(Q)[:, None, None], diag]] @ np.array([4, 1])
    for t in range(1, Q):
        # Trace reduction of the diagonal quadratic, with mixed terms present.
        assert np.array_equal(CHI[MUL[t, DOT[V, applied]]], CHI[DOT[roots[t, :, None], V]])

    codes = {}
    for a, s, tau in CLASSES:
        Y = V//4 ^ MUL[MUL[a, a], V % 4]
        c = slope(Y, 0, 1+s//2, 3*(s % 2))
        d = slope(V//4, V % 4, tau//2, 1+tau % 2)
        codes[a, s, tau] = 4*c+d
    assert len(np.unique(list(codes.values()))) == len(B)
    return codes, applied, roots


def mul512(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 512:
            a ^= 0b1000010001  # x^9+x^4+1
    return c


def modulation():
    def power(a, k):
        v = 1
        while k:
            if k & 1:
                v = mul512(v, a)
            k >>= 1
            a = mul512(a, a)
        return v

    assert all(power(a, 511) == 1 for a in range(1, 512))
    W = np.empty((q, q, T, T), dtype=np.int64)
    for X, z in product(range(q), repeat=2):
        u, v = divmod(X, Q)
        bits = (mul512(mul512(u, v), z) ^ power(u, 17) ^ power(v, 9) ^ power(z, 5))
        value = np.zeros(T, dtype=np.int64)
        for j in reversed(range(4)):
            value = MUL[value, np.arange(T)] ^ ((bits >> (2*j)) & 3)
        W[X, z] = CHI[value, None]*W4
    assert np.all(W.swapaxes(-1, -2) @ W == T*np.eye(T, dtype=int))
    for line in W:
        # Some z has no shared column direction with z=0 on each X-line.
        assert np.any(np.abs(line[0].T @ line).max(axis=(1, 2)) < T)
    return W


def frame_signs(alpha, i):
    """Evaluate all auxiliary rows by bits, independently of Kronecker order."""
    a, s, tau = alpha
    batch, slot = divmod(a, 2)
    free, tail = divmod(i, r)
    x, y0, y1, z = np.indices((h, K, K, N)).reshape(4, -1)
    active, other = (y0, y1) if batch == 0 else (y1, y0)
    # x^3=1 for x nonzero, and Tr(x) is the high bit.
    bit = batch*(x != 0) ^ slot*(x >> 1)
    bit ^= slot*(active == 3) ^ ((0, 0x81, 0x02, 0x1C)[a] >> z & 1)
    parity = np.array([j.bit_count() % 2 for j in range(N)])
    bit ^= parity[active & s] ^ parity[other & free] ^ parity[z & (r*tau+tail)]
    return 1-2*bit


def frame():
    """Unnormalised b, S and C factors, including both free frame indices."""
    b, S, C, A = {}, {}, {}, {}
    x = np.arange(h)
    for a in range(Q):
        batch, slot = divmod(a, 2)
        b[a] = CHI[MUL[2*batch, MUL[MUL[x, x], x]] ^ MUL[slot, x]]
        basis = W4.copy()
        if slot:
            basis[3] *= -1
        Y = W8.copy()
        Y[list(((), (0, 7), (1,), (2, 3, 4))[a])] *= -1
        for s in range(K):
            parts = (basis[:, s, None], W4)
            S[a, s] = np.kron(*(parts if batch == 0 else parts[::-1]))
        for tau in range(L):
            C[a, tau] = Y[:, tau*r:(tau+1)*r]
        for s, tau in product(range(K), range(L)):
            alpha = a, s, tau
            A[alpha] = np.kron(b[a][:, None], np.kron(S[a, s], C[a, tau]))
            by_bits = np.column_stack([frame_signs(alpha, i) for i in range(R)])
            assert np.array_equal(A[alpha], by_bits)
    proj = {key: U @ U.T for key, U in S.items()}
    for a in range(Q):
        assert np.array_equal(sum(proj[a, s] for s in range(K)), K**2*np.eye(K**2, dtype=int))
        block = np.hstack([A[alpha] for alpha in CLASSES if alpha[0] == a])
        assert np.array_equal(block.T @ block, T0*np.eye(K*L*R, dtype=int))
        for g in range(a):
            assert abs(b[a] @ b[g]) == (0 if a//2 == g//2 else 2)
            if a//2 != g//2:
                for s, j in product(range(K), repeat=2):
                    left, right = proj[a, s], proj[g, j]
                    assert np.array_equal(left @ right, right @ left)
    return b, S, C, A, proj


class Column(NamedTuple):
    alpha: tuple
    i: int
    x1: int
    X: int
    z: int
    l: int


def support(codes, applied, roots):
    """Force line meetings, including repetitions at the same physical point."""
    cols = []
    for j, (a, g) in enumerate(product((1, 0), (3, 2))):
        t, X, y, p0 = a ^ g, 10 ^ j, 5 ^ (2*j), 13 ^ j
        for scalar, f in ((a, X), (g, y)):
            for s, tau in product(range(K), range(L)):
                if j and s != tau:
                    continue
                alpha = scalar, s, tau
                code = codes[alpha][f]
                p = p0 ^ roots[t, code] ^ SCALE[INV[t], applied[code, X ^ y]]
                z = (4*s+tau+scalar) % q
                col = Column(alpha, (2*tau+s) % R, p ^ SCALE[t, z], f, z, (s+tau) % T)
                cols.append(col)
                if j == 0 and s == tau:
                    cols.append(col._replace(i=col.i ^ 3, l=col.l ^ 1))
    assert len(cols) == len(set(cols)) == 64
    assert {codes[c.alpha][c.X] for c in cols} == set(range(Q**2))
    assert {c.i for c in cols} == set(range(R)) and {c.l for c in cols} == set(range(T))
    return cols


def physical(alpha, x1, X, z, codes, applied):
    """The q^3 actual signs of U, with broadcasting over requested points."""
    a = alpha[0]
    v1, v2, v3 = POINTS
    phase = (MUL[MUL[a, a], DOT[v1, v2]] ^ DOT[v1, applied[codes[alpha][X], v3]]
             ^ MUL[a, DOT[v2, v3]] ^ DOT[x1, v1] ^ DOT[X, v2] ^ DOT[z, v3])
    return CHI[phase]


def direct_gram(cols, W, codes, applied):
    """Materialise all M signs per chosen column, packed as one Python int."""
    packed = []
    for alpha, i, x1, X, z, l in cols:
        u = physical(alpha, x1, X, z, codes, applied)
        tail = (u[:, None]*W[X, z, :, l]).ravel()
        aux = frame_signs(alpha, i)
        assert np.all(abs(tail) == 1) and np.all(abs(aux) == 1)
        bits = np.packbits(aux[:, None] != tail)
        assert 8*bits.size == M
        packed.append(int.from_bytes(bits, "little"))
    gram = np.array([[M - 2*(x ^ y).bit_count() for y in packed] for x in packed])
    for batch in range(2):
        idx = [i for i, c in enumerate(cols) if c.alpha[0]//2 == batch]
        assert np.array_equal(gram[np.ix_(idx, idx)], M*np.eye(len(idx), dtype=int))
    return gram


def common(col, t, right, W, codes, applied, roots):
    """Unnormalised Fourier and shift maps. Keep only nonzero coordinates."""
    alpha, _, x1, f, z, l = col
    code = codes[alpha][f]
    p = x1 ^ SCALE[t, z]
    table = {}
    for k in range(q):
        p0 = p ^ roots[t, code] ^ SCALE[INV[t], applied[code, f ^ k]]
        key = (k, f, p0) if right else (f, k, p0)
        table[key] = CHI[MUL[INV[t], DOT[z, f ^ k]]]*W[f, z, :, l]
    assert sum(v @ v for v in table.values()) == q*T
    return table


def tests(alpha, beta, X, y, codes):
    """Toy first and second lists. In this example a batch spans all of V."""
    c, d = divmod(codes[alpha][X], Q)
    _, j, sigma = beta
    return (c ^ j ^ sigma ^ y) & 1 == 0, (d ^ c ^ j ^ sigma ^ (y//4)) & 2 == 0


def merged_first(a, g, cols, left, right, factors, codes, coeff):
    """Merge all right classes before applying any target second seed.

    The last axis holds real and imaginary parts as separate integers.
    S_{a,s}^* supplies coordinates on the projected first-seed space.
    """
    b, S, C, _, _ = factors
    merged = {}
    for j, table in right.items():
        beta = cols[j].alpha
        _, k, sigma = beta
        vs, vc = divmod(cols[j].i, r)
        for s in range(K):
            first = S[a, s].T @ S[g, k][:, vs]
            lift = np.outer(first, C[g, sigma][:, vc])
            for key, tag in table.items():
                X, y, _ = key
                # The first test is independent of the target second seed.
                if tests((a, s, 0), beta, X, y, codes)[0]:
                    if (s, key) not in merged:
                        merged[s, key] = np.zeros((K, N, T, 2), dtype=np.int64)
                    merged[s, key] += lift[:, :, None, None]*np.outer(tag, coeff[j])
    out = np.zeros_like(coeff)
    for i, table in left.items():
        _, s, tau = cols[i].alpha
        us, uc = divmod(cols[i].i, r)
        for key, tag in table.items():
            if (s, key) in merged:
                data = merged[s, key][us]
                out[i] += np.einsum("n,ntc,t->c", C[a, tau][:, uc], data, tag)
    return q**2*(b[a] @ b[g])*out


def check_cross(cols, gram, factors, W, codes, applied, roots):
    b, S, C, A, proj = factors
    counts = np.zeros(5, dtype=np.int64)
    changes = np.zeros(5, dtype=np.int64)
    coeff = np.array([(j % 7-3, 3*j % 11-5) for j in range(len(cols))], dtype=np.int64)
    active = 0
    for a, g in product((0, 1), (2, 3)):
        t = a ^ g
        left = {i: common(c, t, False, W, codes, applied, roots)
                for i, c in enumerate(cols) if c.alpha[0] == a}
        right = {i: common(c, t, True, W, codes, applied, roots)
                 for i, c in enumerate(cols) if c.alpha[0] == g}
        expected = np.zeros_like(coeff)
        for i, j in product(left, right):
            u, v = cols[i], cols[j]
            alpha, beta = u.alpha, v.alpha
            _, s, tau = alpha
            _, k, sigma = beta
            X, y = u.X, v.X
            # Matched Walsh coordinates, independently of the common shifts.
            c, d = codes[alpha][X], codes[beta][y]
            llabel = (u.x1 ^ SCALE[t, u.z] ^ roots[t, c] ^ roots[t, d]
                      ^ SCALE[INV[t], applied[c, X] ^ applied[d, X]])
            rlabel = v.x1 ^ SCALE[t, v.z] ^ SCALE[INV[t], applied[c, y] ^ applied[d, y]]
            hit = llabel == rlabel
            phase = CHI[MUL[INV[t], DOT[u.z ^ v.z, X ^ y]]]
            tag = W[X, u.z, :, u.l] @ W[y, v.z, :, v.l]
            aux = A[alpha][:, u.i] @ A[beta][:, v.i]
            assert gram[i, j] == q**2 * hit * phase * tag * aux

            # Negative controls. Freezing one color at zero cancels its
            # contribution on the two sides. Count actual Gram differences.
            def frozen(e, f):
                off = roots[t, e] ^ roots[t, f]
                move = SCALE[INV[t], applied[e, X ^ y] ^ applied[f, X ^ y]]
                match = u.x1 ^ v.x1 ^ SCALE[t, u.z ^ v.z] == off ^ move
                return match * phase * tag

            no_root = llabel ^ roots[t, c] ^ roots[t, d] == rlabel
            altered = np.array([frozen(c % Q, d % Q), frozen(c//Q*Q, d//Q*Q),
                                no_root*phase*tag, hit*tag, hit*phase*T*(u.l == v.l)])
            changes += (q**2 * aux * altered != gram[i, j])

            # Resolve the first seeds on the common row space. Each raw
            # projection contributes a factor K^2, cleared on the other side.
            us, uc = divmod(u.i, r)
            vs, vc = divmod(v.i, r)
            x = proj[g, k] @ S[a, s][:, us]
            z = proj[a, s] @ S[g, k][:, vs]
            resolved = (b[a] @ b[g])*(x @ z)*(C[a, tau][:, uc] @ C[g, sigma][:, vc])
            assert resolved == K**4*aux
            keys = left[i].keys() & right[j].keys()
            assert len(keys) == int(hit)
            values = np.zeros(3, dtype=np.int64)
            for key in keys:
                f, k0, _ = key
                F, G = tests(alpha, beta, f, k0, codes)
                _, H = tests(beta, alpha, k0, f, codes)
                values += (left[i][key] @ right[j][key])*resolved*np.array([1, F, G and H])
            F, G = tests(alpha, beta, X, y, codes)
            _, H = tests(beta, alpha, y, X, codes)
            assert np.array_equal(q**2*values, K**4*gram[i, j]*np.array([1, F, G and H]))
            expected[i] += gram[i, j]*F*coeff[j]
            counts += np.array([1, hit, *list(values != 0)])
        actual = merged_first(a, g, cols, left, right, factors, codes, coeff)
        assert np.array_equal(actual, expected)
        active += np.count_nonzero(np.any(actual, axis=1))
    pairs, hits, nz, first, both = counts
    assert 0 < hits < pairs and 0 < first < nz and 0 < both < nz
    largest = int(abs(gram - np.diag(gram.diagonal())).max())
    print(f"Cross pairs={pairs}, matched={hits}, nonzero={nz}, first-list={first}, "
          f"two second-lists={both}, max selected correlation={Fraction(largest, M)}")
    assert np.all(changes > 0)
    print("Changed cross entries dropping B1, B2, e_t, phase or modulation:", *changes)
    assert active > 0
    print(f"First-list merge: nonzero Gaussian-integer outputs across group pairs={active}")


def structural_kernel(factors, W, codes, applied):
    """Lift a frame relation to the unchanged matrix, using v=e_0+e_1."""
    b, S, C, A, _ = factors
    assert np.all(b[0]-b[1]+b[2]-b[3] == 0)
    target = np.ones(K**2*N, dtype=int)
    weights = {}
    for alpha in CLASSES:
        a, s, tau = alpha
        weights[alpha] = (-1)**(a % 2)*(np.kron(S[a, s], C[a, tau]).T @ target)
    width = sum(np.count_nonzero(w) for w in weights.values())
    assert 1 < width <= T0+1 and not np.any(sum(A[c] @ weights[c] for c in CLASSES))
    X = 11
    x1, z = np.indices((q, q)).reshape(2, -1)
    coeff = (W[X, z, 0, :] + W[X, z, 1, :])//2
    assert np.all(np.count_nonzero(coeff, axis=1) == T//2)
    tag_sum = np.einsum("pjl,pl->pj", W[X, z], coeff)
    v1, v2, v3 = POINTS
    expected = ((v1 == 0) & (v3 == 0))*CHI[DOT[X, v2]]*(q*q*T//2)
    expected = expected[:, None]*np.array([1, 1, 0, 0])
    # Compute all physical entries in each active class. Only 2q per
    # frame row can survive, so accumulate these after checking the zeros.
    output = np.zeros((T0, 2*q), dtype=np.int64)
    for alpha, w in weights.items():
        if not w.any():
            continue
        raw = physical(alpha, x1[:, None], X, z[:, None], codes, applied).T @ tag_sum
        assert np.array_equal(raw, expected)
        output += (A[alpha] @ w)[:, None]*raw[expected != 0]
    assert not output.any()
    size = width*np.count_nonzero(coeff)
    assert size == width*q*q*T//2
    print(f"Structural kernel on unchanged signs: auxiliary support={width}, "
          f"column support={size}, nonzero output rows=0")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    colors, action, shifts = color_tables()
    tags = modulation()
    frame_data = frame()
    chosen = support(colors, action, shifts)
    direct = direct_gram(chosen, tags, colors, action)
    print(f"Finite algebra only: M={M}, n={n}, T0={T0}, R={R}, color pairs={Q**2}, "
          f"columns={len(chosen)}, direct signs={M*len(chosen)}, Gram entries={direct.size}")
    check_cross(chosen, direct, frame_data, tags, colors, action, shifts)
    structural_kernel(frame_data, tags, colors, action)
