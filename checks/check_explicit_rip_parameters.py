"""Exact rational and integer checks for explicit_rip.tex.

Only exponent bookkeeping, integer dimension selectors and selected source
guards are checked. See the manuscript and Lean sources for the operator bounds.
Run with Python 3.10 or newer and assertions enabled.
"""
from fractions import Fraction as F
from math import isqrt, lcm, prod
from pathlib import Path

from check_slope_sampler import check_rates


D = 3200
GAMMA, gamma = F(1, 1000 * D), F(1, 100 * D)
sigma, kappa = F(".80"), F(".77")
target = F(2, 3) + F(1, 10**5)
# The following variables are exponents in J.
Q, K, L, rf = 2, 2, 7, 4
mf, nf = L + rf, F("11.1")
height, h = F(56, 5), F(23, 20)
eta, d0 = mf - nf, mf - nf - h
rho, copies = Q + d0, F(1, 20)


def local():
    s = 112
    inverse, final, cutoff = F(".01"), F(".008"), F(".81")
    assert cutoff - sigma == inverse > final
    # The squared layer cost is o(T^.002).
    exp2 = 2 * inverse + F(".002")
    size = sigma + exp2
    energy = 2 * sigma + 2 * exp2
    assert (exp2, size, energy) == (F(".022"), F(".822"), F("1.644"))
    # The entropy deficit costs log K, the distance costs at most 2*11 log K.
    overlap = (1 + 2 * 11) * energy
    assert overlap == F("37.812")
    assert size + overlap == F("38.634") < 39 and sigma + overlap < 39
    assert D - 39 > F("1.47") * F(2*D, 3) > 2*s
    bias = F(D, 24) - F(3*39, 8)
    assert bias == F(2849, 24) > 118 > s
    assert F(".01") * (s - 1) == F("1.11") > 1
    # Squared-overlap lower bound and the two constant-vector moments.
    lower = -exp2 - overlap
    upper = (1-s) + (2-s) + 2*s*cutoff
    assert (2*s-3) + 1 == 2*s-2
    assert lower == -F("37.834") and upper == -F("39.56")
    assert lower - upper == F("1.726") > 0
    # Local thresholds in Appendices A and B. No global size claim.
    u = 21
    assert 16 * ((D - 39)*u + 1) <= 2**u
    assert F("1.47") * (F(2*D, 3) + F(2, u)) <= D - 39
    assert (bias - F(1, 2) - 118) * u >= 1
    u = 2**14
    C = prod(range(1, 2*s, 2)) + 1
    assert C <= 2**(8*s) and 8*s <= F(".11")*u
    assert 16*s < (lower - upper)*u
    # ln 2 < 1. The last ratio 2^(u/500)/u is increasing here.
    assert 2 * (1 + (D + sigma)*u) <= 2**13 * u
    assert (2**13 * u)**500 <= 2**u
    assert (u+1)**500 < 2*u**500
    # All affine inequalities on r/n in the axis argument, at the endpoints.
    for r in (F("1.47"), F("1.5")):
        p, t = r-1, 3*r-4
        w_max = (1-2*p) / 3
        assert 0 < t <= F(1, 2)
        assert p - F(1, 6) > F(".30") > t/4
        assert p - F(1, 8) > t/8 and p > t/2
        assert p - t/4 > F(1, 3)
        assert (1+w_max)/2 >= p + w_max
        assert p - w_max >= t and 2*p - F(1, 2) - w_max/2 >= t
    print(f"Walsh energy exponent {energy}, overlap exponent {overlap}, bias {bias}")
    print(f"Dual powers {upper} < {lower}, saving {lower-upper}, line saving 111/100")


def geometry():
    heavy = sigma-kappa
    assert heavy == F(".03")
    quotient = F(1, 1000)  # log_T |U| <= D J / b
    popularity, slot = F(".02"), F(".04")
    list_saving = min(heavy-quotient, popularity-2*quotient)
    assert popularity < slot and list_saving == F(".018") > 9*GAMMA*D == F(".009")
    # The first union costs H_2 <= H_1^Gamma, then K <= H_2^(Gamma/2).
    assert 1-4*GAMMA+GAMMA < 1-2*GAMMA
    assert 1-2*GAMMA+GAMMA/2 == 1-3*GAMMA/2
    assert 9*GAMMA-3*GAMMA == 6*GAMMA > 4*GAMMA
    mass = 1-2*slot-F(".01")-kappa
    inverse_threshold = F(".05")
    assert mass == F(".14") and mass-inverse_threshold == F(".09") > 0
    assert min(1-slot, inverse_threshold)/2 == F(".025") > F(".008")
    common, ordinary = F(".025"), F(".02")
    assert heavy > common > 2*D*gamma and heavy > ordinary > D*gamma
    print(f"Geometry: heavy={heavy}, list={list_saving}, missed mass={mass}, "
          f"walk margin={common-2*D*gamma}, atom margin={ordinary-D*gamma}")


def samplers():
    # The two loss exponents in the restricted sum and quotient argument.
    assert 3*(26+2)+1 == 85 and 20*3 == 60
    assert 1+3 == 4 and F(1, 32)/(1-F(1, 4)) < F(1, 16)
    assert 2*(64**2)*2*4 == 2**16
    assert 4*256 == 1024 < 2**12
    assert F(200) + F("1.05") - 85*F("2.2") == F("14.05")
    assert 140 - F("1.05") - 60*F("2.2") == F("6.95")
    assert F("1.05") - 4*F("2.2") == -F("7.75")
    assert F(4, 200) + (2*F("1.05") - F("2.2"))/2 == -F(".03")
    counts = check_rates(D, False)
    assert counts == (2493, 1966) and sum(counts) == 4459
    R = 200*D
    assert R*gamma == 2 and F(1, R-1) <= 9*gamma/16
    # Joint mass includes the prefix. Its length enters the rare-event term only.
    assert 3*gamma/4 - 9*gamma/16 - 2*gamma/32 == gamma/8
    assert 7*gamma/8 - 3*gamma/4 == gamma/8
    assert gamma*1000*D == 10 and F(1, 5*2) <= F(1, 8)
    assert (1+1, 4+3, 4-1) == (K, L, 3)
    M1 = (2*R**2)**sum(counts)
    M2 = M1*(1000*D)
    assert GAMMA*M2 == M1
    assert (M1.bit_length(), M2.bit_length()) == (176467, 176489)
    assert 2**(40*4412) < M2 <= 2**(40*4413)
    assert (4413*448+21) == 1977045
    assert 2**21 > 960100
    pencil = 4*6 + 6*3 + 3*4 + 3
    slots = 2*(1+5*sum(counts))
    per_bit, base = 2*(2+8*sum(counts)), 2*3*sum(counts)
    assert (pencil, slots, per_bit, base) == (57, 44592, 71348, 26754)
    assert 2*pencil + 6*slots + per_bit + base + 4*6 + 1 == 365793
    print(f"Slope steps {counts} = {sum(counts)}, integer lengths {M1.bit_length()}, "
          f"{M2.bit_length()} bits")
    return M1, M2


def losses():
    assert mf == 11 < height and eta == -F(1, 10)
    assert d0 == -F(5, 4) and rho == F(3, 4)
    assert rf == L - 3
    assert h + nf == F(49, 4)
    first, second = 1, 3  # savings in the two sampler errors
    special = (1-h)/2
    mixed = (max(Q-1, Q-first, 1)-h)/2
    ordinary = Q + (d0-second)/2
    ordinary2 = Q - h/2 - nf/2 + L-second
    assert mixed == special == -F(3, 40)
    assert ordinary == ordinary2 == -F(1, 8)
    assert max(mixed, ordinary) < eta/2 == -copies == -F(1, 20)
    assert (rho - copies)/height == F(1, 16)
    assert eta/(2*height) == -F(1, 224)
    assert height - 1 == F(51, 5)
    base = (2*D+kappa)/(3*D+1)
    cap = F(2*D+1, 3*D+1)
    assert base-F(2, 3) == F(31, 300*(3*D+1))
    assert base-target == F(2197, 2880300000) > 0
    assert cap > base and cap-F(2, 3) == F(1, 3*(3*D+1))
    print(f"J powers ordinary {ordinary}, mixed {mixed}, within group {eta/2}")
    print(f"Sparsity target {target}, limit {base}, slack {base-target}, kernel {cap}")


def divisibility(M1, M2):
    # Use actual sampler lengths. Only bit lengths of the enormous spaces
    # are constructed. The eventual comparisons are checked deep in the
    # asymptotic range as well as testing rounding before that range.
    for j in (1, 2, 432, 433, 434, 448, 512):
        log_J = 40*j
        J, log_Q = 1 << log_J, 2*log_J
        b = 1000*D*J
        assert 2*b < J**2
        step = lcm(2*D, b*M1, b*M2)
        assert step == b*M2
        floor_E = 1 << (448*j)
        assert floor_E**5 == J**56
        increment = 800*M2*j*J
        E = increment*((floor_E+increment-1)//increment)
        m = 4000*(E//j)
        d = log_Q*m
        assert d == 320000*E and m == step*(E//increment)
        assert 320000*floor_E <= d < 320000*floor_E+log_Q*step
        assert m % (2*D) == m % (b*M1) == m % (b*M2) == 0
        n0 = d//b
        assert 10*J*n0 == E
        assert n0 % M2 == 0 and n0*1000*D >= (1 << (408*j))
        log_T0 = (80*J+490)*j
        log_R = log_J*(K*(J-1)+rf)
        log_M = log_T0 + 3*d + d//D
        log_gap = (3*D+1)*(log_Q*step)//D
        assert log_gap == 960100*increment
        assert log_M == 960100*E+80*j*J+490*j
        assert log_M % 2 == log_T0 % 2 == log_R % 2 == 0
        assert log_R > 0 and log_Q + log_J*(K+L) + log_R == log_T0+30*j
        assert log_J*copies == 2*j and log_J*(rho-copies) == 28*j
        assert log_J*(h+nf) == 490*j
        if j >= 448:
            assert 2*d+kappa*d/D-1 > target*(log_M+30*j+log_gap+2)
            assert n0//M2 > log_J*K*2*1000*D
            for mi in (b*M1, b*M2):
                # H=2^(d/mi), so this stronger integer comparison suffices.
                assert mi >= 2 and (2+2*mi**2).bit_length() <= 2*GAMMA*(d//mi)
            assert 2*b*log_Q < d*F(".005")/D
    print("Actual divisors checked at j = 1, 2, 432, 433, 434, 448, 512")


def selectors(M2):
    """Compute solely with exact log2 floors, including an admissible level.

    For each binary length test a power of two and the upper endpoint just
    below the next power. No matrix, field or dimension of that size is built.
    """
    trials = 0
    for j in (448, 512, (M2.bit_length()+39)//40):
        J = 1 << (40*j)
        inc = 800*M2*j*J
        block = 960100*inc
        shift = 80*j*J + 520*j
        first = 1 << (448*j+21)
        last = (1 << (448*j+469))-1
        # The first attainable exact fit at this level, and both sides of it.
        exact = shift+block*((first-shift+block-1)//block)
        assert first < exact < last
        assert ((first-1).bit_length()-1-21)//448 == j-1
        assert ((last+1).bit_length()-1-21)//448 == j+1
        for t in (first, exact-1, exact, exact+1, last):
            assert (t.bit_length()-1-21)//448 == j
            E = ((t-shift)//block)*inc
            assert E >= 1 << (448*j) and E % inc == 0
            br = 960100*E+80*j*J+490*j
            bc = br+30*j
            assert bc <= t < bc+block and br % 2 == 0
            assert t+1 <= 960101*E
            rows_tensor = t-br-2*j
            assert rows_tensor >= 0 and rows_tensor+bc == t+28*j
            assert target*(t+1) <= 640077*E
            for ceil_log in (t, t+1):
                cols_tensor = 2*((ceil_log-bc+1)//2)
                assert cols_tensor >= 0 and bc+cols_tensor-2 < ceil_log <= bc+cols_tensor
                out_rows = br+cols_tensor+2*j
                assert out_rows % 2 == 0 and target*out_rows <= 640077*E
                assert 28*j-1 <= ceil_log-out_rows <= 28*j
                trials += 1
        if j == (M2.bit_length()+39)//40:
            assert J >= M2 > J >> 40
            assert j >= 4
        print(f"Integer selector at j = {j}, M2 <= J is {M2 <= J}, "
              f"largest exponent represented in {last.bit_length()} bits")
    print(f"Checked {trials} prescribed lengths with both dimension conventions")


def dyadic():
    # Certify both strict and weak sides by squared integer comparisons.
    values = set(range(1, 258))
    for w in (1, 7, 31, 64, 127, 1024):
        values.update((4**w-1, 4**w, 4**w+1))
    precisions = (0, 1, 2, 3, 7, 8, 17, 32, 63, 64, 127, 256, 1024, 2048)
    for rows in values:
        for p in precisions:
            unit = 1 << (2*p)
            z = isqrt(unit//rows)
            assert rows*z*z <= unit < rows*(z+1)**2
            w = (rows.bit_length()-1)//2
            if rows == 4**w and p >= w:
                assert z == (1 << (p-w))
    print(f"Dyadic normalization checked on {len(values)*len(precisions)} cases")


def numeric_queries():
    """Decode the header, sign and precision address ranges independently."""
    trials = 0
    for n in [*range(32), 127, 128, 1023, 2**64-1]:
        limit = 4*(n+1)
        for w in range((limit.bit_length()-1)//2 + 1):
            M = 4**w
            for p in {0, 1, max(0, w-1), w, w+1, 127, 256}:
                s = n+p+2
                r = limit+p+1
                assert M <= limit < r <= 5*(n+p+1)
                bits = [int(w+k == r-(limit+1)) for k in range(p+1)]
                v = sum(b << k for k, b in enumerate(bits))
                assert v == isqrt((1 << (2*p))//M)
                assert abs(v*(1 << w) - (1 << p)) < (1 << w)
                assert M*n+3+(p+1) <= s**4
                assert M*n*(p+2)+3 <= (n+1)*s**2+3 <= s**3
                trials += 1
    print(f"Shared bits, precision addresses and full output counts checked on {trials} cases")


def source_guard():
    root = Path(__file__).resolve().parents[1] / "proof"
    docs = sorted(p for p in root.glob("*.tex") if p.name != "explicit_rip_zh.tex")
    source = "\n".join(p.read_text(encoding="utf-8") for p in docs)
    for fragment in ("D=3200", "q^2T^{.77}", "qT^{.80}", "s=112", "T^{-1.644}",
                     "T^{-37.834}", "T^{-118}", "K_0^{-23}", "T^{-.14+o(1)}",
                     "J^{11}", "J^{56/5}", "M^{2/3+10^{-5}}", "4459", "J^{3/4}",
                     "J^{23/20}", "J^{111/10}", "J^{-3/40}", "J^{-1/8}", "J^{-1/20}",
                     "K&=J^2", "L&=J^7", "R&=K^{J-1}r_f", "T^{3-.38s}",
                     "T^{2-s}", r"(\log M)^{-1/224}", r"(\log M)^{1/16}",
                     r"2^{-\gamma l_k/8}", r"r=\lfloor H^{1-6\Gamma}\rfloor+1",
                     r"2+2m_*^2\le H^{2\Gamma}", "I_j=800M_2jJ", "960100E",
                     "640077E", "200003", "300000", "960100I_j", "520j",
                     "1977045", "176489", "4413", "M=4^w", "365793", "272J^{23}",
                     "44592", "71348", "26754", "114q^8", "ExplicitRIP.Statement.answer"):
        assert fragment in source, fragment
    for stale in ("q^2T^{.76}", "D=2^{18}", "qT^{.82}", "10^{-7}", "5398/75",
                  "q^{-1/128}", "r=896", "D=2^{15}", "J^{94}", "187/2", "185/2",
                  "5402/75", "10^{-6}", "1/4700", "1/3-o(1)", "lem:pencils"):
        assert stale not in source, stale
    print(f"Version guards passed for {len(docs)} TeX files")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    local()
    geometry()
    samplers_lengths = samplers()
    losses()
    divisibility(*samplers_lengths)
    selectors(samplers_lengths[1])
    dyadic()
    numeric_queries()
    source_guard()
