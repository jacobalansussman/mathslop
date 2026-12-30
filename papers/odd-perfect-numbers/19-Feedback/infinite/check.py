"""Finite checks for the alternating cuts and real-base construction. Python 3.11+."""
from decimal import Decimal as R, localcontext
from fractions import Fraction as F


def check(condition):
    if not condition:
        raise ArithmeticError("failed alternating cut or real-base check")


def chain(pairs, offset):
    # m[i][j] counts deliveries i -> j. Truncate after the last odd index.
    m = [{} for _ in range(2 * pairs)]
    for n in range(pairs):
        x, y, l = 2 * n, 2 * n + 1, 2 * (offset + n) + 1
        m[x][y], m[y][x] = 4, 2
        if n + 1 < pairs:
            m[y][y + 1], m[y + 1][y] = 2 * l, 4 * (l - 8)
    a = [sum(m[j][i] for j in row) for i, row in enumerate(m)]
    z = [F(1)]
    for j in range(len(m) - 1):
        z.append(z[j] * m[j + 1][j] / m[j][j + 1])
    check(len(set(z)) == len(z) and min(z) > 0)
    for n in range(pairs):
        prod = F(1)
        for k in range(-4, 0):
            prod *= F(2 * (offset + k) + 1, 2 * (offset + n + k) + 1)
        check(z[2 * n] == prod == 2 * z[2 * n + 1])
    for j, row in enumerate(m):
        check(a[j] >= 2 and a[j] % 2 == 0)
        check(a[j] * z[j] == sum(c * z[i] for i, c in row.items()))
    return m, a, z


def reachable(m, root, allowed):
    seen, stack = {root}, [root]
    check(allowed(root))
    while stack:
        i = stack.pop()
        for j in m[i]:
            if j not in seen and allowed(j):
                seen.add(j)
                stack.append(j)
    return seen


def cuts(pairs):
    # Rational size controls with total positive drift 1/3 and one sink.
    m, a, z = chain(pairs, 2000)
    size = len(m)
    vertices = range(size)
    t = [F(20)]
    for j in range(size - 1):
        flux = F(j + 1, 3 * (size - 1))
        t.append((m[j + 1][j] * t[j] + flux) / m[j][j + 1])
    for j in vertices:
        drift = sum(c * t[k] for k, c in m[j].items()) - a[j] * t[j]
        check(drift == (F(1, 3 * (size - 1)) if j < size - 1 else F(-1, 3)))
    total, layers = 0, 0
    for w in ([1] * size, [1 + (j * j + 5) % 7 for j in vertices],
              [1 + (11 * j + 7) % 41 for j in vertices]):
        d = [sum(c * w[k] for k, c in m[j].items()) - a[j] * w[j] for j in vertices]
        check(sum(d) == 0)
        price, density = [t[j] / w[j] for j in vertices], [z[j] / w[j] for j in vertices]

        def high(u):
            return reachable(m, root, lambda j: density[j] >= u)

        def low(T):
            return reachable(m, root, lambda j: price[j] <= T)

        for root in vertices:
            for u in density:
                if u <= density[root]:
                    A = high(u)
                    check(len(A) == size or sum(d[i] for i in A) >= 1)
                    total += 1
            for T in price + [F(1)]:
                if T >= max(1, price[root]):
                    check(sum(d[i] for i in low(T)) <= 0)
                    total += 1
            A = high(density[root])
            steps = 0
            while len(A) < size:
                C = low(max(1, max(price[j] for j in A)))
                check(A < C and any(d[i] < 0 for i in C - A))
                new = high(min(density[j] for j in C))
                check(C <= new and (len(new) == size or any(d[i] > 0 for i in new - C)))
                A = new
                steps += 1
            layers = max(layers, steps)
    return total, layers


def real_prefix(pairs):
    # Check the original log equations, including the finite geometric-sum
    # numerator. Decimal underflow of a tiny numerator correction is harmless
    # here and is not used for any infinite or exact arithmetic conclusion.
    offset = 10**14
    m, a, z = chain(pairs + 1, offset)
    with localcontext() as ctx:
        ctx.prec = 84
        t = [R("20.5")]
        flux = R(0)
        for j in range(2 * pairs):
            b = ((1 - (-(a[j] + 1) * t[j]).exp()) / (1 - (-t[j]).exp())).ln()
            check((-t[j]).exp() / 2 <= b <= 2 * (-t[j]).exp())
            flux += b
            t.append((m[j + 1][j] * t[j] + flux) / m[j][j + 1])
            drift = sum(c * t[i] for i, c in m[j].items()) - a[j] * t[j]
            check(abs(drift - b) < R("1e-64"))
            check(t[j] >= 10 and 0 < flux < R("0.151"))
            if j % 2 == 0:
                check(t[j] >= t[0] + (j // 2) * R("1e-10") / 12)
    return 2 * pairs


if __name__ == "__main__":
    check(F(27, 10)**10 > 20000 and F(11, 4)**21 < 5 * 10**9)
    check(F(84, 10**14) < F(1, 10**12))
    check(F(49, 100) - F(1, 100) - F(1, 3) > F(1, 12))
    check(F(4 * 241, 20000) < F(1, 20))
    tests = [cuts(p) for p in (2, 3, 5, 8, 12)]
    check(max(k for _, k in tests) >= 5)
    print("Exact weighted cuts:", sum(n for n, _ in tests),
          "maximum alternating rounds:", max(k for _, k in tests))
    print("Real-base numerical log equations:", real_prefix(256))
