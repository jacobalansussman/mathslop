"""Exact checks for Odd-perfect-mutual-cancellation-cycles.md."""

from math import gcd, isqrt


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (
                (limit - p * p) // p + 1
            )
    return [p for p in range(2, limit + 1) if sieve[p]]


def is_prime(n, trial_primes):
    if n < 2:
        return False
    for p in trial_primes:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    return True


def sequence(count):
    xs = [1, 3]
    while len(xs) < count:
        xs.append(5 * xs[-1] - xs[-2] - 1)
    return xs


def check_sequence():
    xs = sequence(60)
    for i in range(len(xs) - 1):
        a, b = xs[i], xs[i + 1]
        assert a * a + b * b - 5 * a * b + a + b + 1 == 0
        assert (b * b + b + 1) % a == 0
        assert (a * a + a + 1) % b == 0
        assert gcd(a, b) == 1
        if 0 < i < len(xs) - 1:
            assert xs[i - 1] * xs[i + 1] == a * a + a + 1
    print("sequence identities", len(xs) - 1)


def check_mod_31():
    expected = [1, 3, 13, 30, 12, 29, 8, 10, 10, 8, 29, 12, 30, 13, 3, 1]
    a, b = 1, 3
    observed = []
    states = set()
    while (a, b) not in states:
        states.add((a, b))
        observed.append(a)
        a, b = b, (5 * b - a - 1) % 31
    assert (a, b) == (1, 3)
    assert observed == expected
    assert 0 not in observed
    print("mod-31 period", len(observed))


def factor_candidates(n, trial_primes):
    out = []
    for p in trial_primes:
        if p * p > n:
            break
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        out.append(n)
    return out


def check_prime_pairs(limit=200_000):
    trial = primes_up_to(limit + 1)
    found = []
    for p in trial:
        if p < 3 or p >= limit:
            continue
        component = p * p + p + 1
        for q in factor_candidates(component, trial):
            if q > p and is_prime(q, trial) and (q * q + q + 1) % p == 0:
                found.append((p, q))

    xs = sequence(40)
    expected = []
    for a, b in zip(xs, xs[1:]):
        if a >= limit:
            break
        if a >= 3 and is_prime(a, trial) and is_prime(b, trial):
            expected.append((a, b))
            assert (a * a + a + 1) % (b * b) != 0
            assert (b * b + b + 1) % (a * a) != 0
    assert found == expected
    print("mutual prime pairs below", limit, found)


def network_ratio(prime_set):
    q0 = q1 = q2 = 1
    components = {p: p * p + p + 1 for p in prime_set}
    for p in prime_set:
        incoming = 0
        for t in prime_set:
            value = components[t]
            while value % p == 0:
                incoming += 1
                value //= p
        if incoming == 0:
            q0 *= p
        elif incoming == 1:
            q1 *= p
        else:
            q2 *= p
    return q2, q0**5 * q1**2


def check_two_prime_additions(limit=20_000):
    primes = [p for p in primes_up_to(limit - 1) if p >= 3]
    base = (3, 13, 61)
    base_num, base_den = network_ratio(base)
    checked = 0
    for i, a in enumerate(primes):
        if a in base:
            continue
        for b in primes[i + 1 :]:
            if b in base:
                continue
            num, den = network_ratio(base + (a, b))
            assert num * base_den < base_num * den
            checked += 1
    print("two-prime additions", checked)


def main():
    check_sequence()
    check_mod_31()
    check_prime_pairs()
    check_two_prime_additions()


if __name__ == "__main__":
    main()
