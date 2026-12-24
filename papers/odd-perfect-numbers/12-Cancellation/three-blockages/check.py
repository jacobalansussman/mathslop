"""Run with python3 -B check.py, Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O so all checks are enabled.")


def G(x, j):
    return sum(x**k for k in range(j))


def chains():
    # Coefficient equality by interpolation at nine points, degree <= 8.
    for x in range(9):
        rhs = (x*x-x+1)*(x**6+3*x**5+5*x**4+6*x**3+7*x*x+6*x+3)
        assert G(G(x, 5), 3) == rhs
    assert all(G(x, 7) % 3 == 1 for x in range(3))
    assert all(G(1, j) % j == 0 for j in (3, 5, 7))
    # Full residue set, even allowing 0 for the initial base.
    for prefix, cycle, death in [("", "57", 27), ("", "75", 26),
                                 ("3", "57", 24), ("3", "75", 25)]:
        states = [set(range(41))]
        for c in prefix + cycle*14:
            states.append({G(x, int(c)) % 41 for x in states[-1]} - {0})
            if not states[-1]:
                break
        assert not states[-1] and len(states)-1 == death
        tail = [sorted(s) for s in states[-4:-1]]
        assert tail == [[16, 28], [35], [16]]
        print(f"{prefix}({cycle})... mod 41: final sets {tail}, empty at {death}")
    for j in (5, 7):
        for x in (3, 5):
            H = 4*G(x, j)-3
            assert isqrt(H)**2 < H
        # Exact coefficients of both gaps at x = 7 + t via binomial shift.
        U8 = [6, 8, 16] if j == 5 else [5, 6, 8, 16]
        HH = [64]+[256]*(j-1)
        for delta, sign in [(0, 1), (1, -1)]:
            a = U8.copy()
            a[0] += delta
            v = HH.copy()
            for i, b in enumerate(a):
                for k, c in enumerate(a):
                    v[i+k] -= b*c
            shift = [sign*sum(comb(d, i)*v[d]*7**(d-i)
                              for d in range(i, len(v))) for i in range(len(v))]
            assert shift[0] > 0 and min(shift) >= 0
            print(f"j={j}, 64 x gap {delta}, translated coefficients: {shift}")
    for n in range(1, 4):
        for lens in combinations((3, 5, 7), n):
            print(f"incoming {lens}: degree multiple {prod(j-1 for j in lens)}")


def mergers_and_abundancy():
    assert {x for x in range(5) if G(x, 7) % 5 == 1} == {0, 4}
    assert {y for y in range(7) if G(y, 5) % 7 == 1} == {0, 6}
    assert all(G(t, 3) % 5 != 4 for t in range(5))
    assert G(1, 5) % 3 == 2
    assert G(11, 5) < G(5, 7) < G(12, 5)
    assert G(3, 7) < G(7, 5) < G(5, 7)
    assert F(19,18)*F(13,12)**2 < F("1.24")
    assert F(7,6)*F(48,47) < F("1.20")
    for x, loose, cubic in [(3, "1.52", "1.58"), (5, "1.26", "1.29")]:
        assert F(x, x-1)*F(x**4-1, x**4-2) < F(loose)
        y = G(x, 3)
        assert F(y, x*x)*F(y-1, y-2) < F(cubic)
    assert max(152*129, 158*126, 158*124) < 20000
    I = prod(F(G(x, 3), x*x) for x in (3, 5, 13, 31))
    assert I > 2
    print(f"Surviving two path heads force abundancy >= {I} > 2.")


def exp_lower(t, n=160):
    # For t>0 all omitted terms are positive.
    term = total = F(1)
    for j in range(1, n+1):
        term *= F(t, j)
        total += term
    return total


def fixed(x, n=9):
    # Rounded up to n decimal places, for nonnegative inputs.
    a = -(-x.numerator * 10**n // x.denominator)
    return f"{a // 10**n}.{a % 10**n:0{n}d}"


def neg_power_bounds(h, e):
    """Enclose h^(-e/100) in a rational interval of width 10^-12."""
    assert h > 1 and e > 0
    scale = 10**12
    lo, hi = 0, scale
    target = scale**100 * h.denominator**e
    coeff = h.numerator**e
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**100 * coeff <= target:
            lo = mid
        else:
            hi = mid
    assert lo**100 * coeff <= target < hi**100 * coeff
    return F(lo, scale), F(hi, scale)


# External data from Alderliefste et al., Lemma 4.2, v3.
DATA = {3: (F("3.23506"), F("646.38045"), F(".3175")),
        5: (F("3.47183"), F("396.37253"), F(".1874")),
        7: (F("4.23811"), F("264.25570"), F(".11078"))}


def sieve():
    log_X_hi = F("15.201805")
    assert exp_lower(log_X_hi) > 4_000_000
    for b, J, d in DATA.values():
        assert (d**100)*(b+log_X_hi)**299 < (F("2.99")*J)**100
    # log 2 = 2 atanh(1/3) > the partial sum below.
    log2lo = 2*sum(F(1, (2*i+1)*3**(2*i+1)) for i in range(12))
    assert log2lo > F(".69314")
    assert 1_000_000*log2lo > 27*25672
    for g, k, cap, classes, limit, gap, logk_hi in [
        (49, 7, 10**8, (3, 5), ".686", ".007", "1.945911"),
        (104, 10, 10**20, (3, 5, 7), ".690", ".003", "2.302586")]:
        assert exp_lower(F(logk_hi)) > k
        sqrtYlo = exp_lower(F(g, 2))
        assert sqrtYlo/k > 4_000_000
        invY = 1/sqrtYlo**2
        E = 1+F(1, 10**18)
        assert 1+6*invY/(1-7*invY) <= E
        M = 2*(cap+1)/(k*sqrtYlo)
        for j in classes:
            b, _, d = DATA[j]
            # Original integral has nonnegative numerator. Replacing h by a
            # smaller value before Jensen increases the integrand everywhere.
            h = F(g, 2)+b-F(logk_hi)
            first = 2*(1+F(1, k*k))*neg_power_bounds(h, 99)[1]/F(".99")
            second = (1-invY)*neg_power_bounds(h+F(1, 2), 199)[0]
            M += E*(first-second)/d
        upper = (M+invY)/(1-invY)
        assert upper < F(limit) < log2lo
        assert (1-invY)*log2lo-M-invY > F(gap)
        print(f"g={g}, cap={cap}, log abundancy upper <= {fixed(upper)}, "
              f"unlabelled reciprocal requirement > {gap}")


def transfer():
    theta, eta, kappa = F(13, 25), F(1, 100), F(1, 2000)
    assert theta < F(10, 19)
    assert theta*F(19, 10) < 1-eta and 2*theta < F(11, 10)-eta
    assert 4*kappa < eta and F(19, 10)+4*kappa < 2
    powers = [2-i for i in range(5)]
    assert powers[-1]+1 == -1
    coefficient = 0
    for _ in range(4):
        coefficient = 2*(1+coefficient)
    assert coefficient == 30
    print("Four cuts: log powers", powers, "recurrence coefficient", coefficient)
    print("Pointwise test: 0.52 passes the two strict exponent comparisons.")
    print("No exponential-sum bound or OPN conjecture tested by these checks.")


if __name__ == "__main__":
    chains()
    mergers_and_abundancy()
    sieve()
    transfer()
