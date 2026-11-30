"""Exact witness-predicate regression tests; not a solver for MATH-10316."""
from math import gcd, isqrt


def sigma(n):
    if type(n) is not int or n < 1:
        raise ValueError('positive integer required')
    total = 0
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            total += d
            q = n // d
            if q != d:
                total += q
    return total


def witness(a, b):
    return (type(a) is int and type(b) is int and a > 0 and b > 0
            and a != b and gcd(a, b) == 1
            and sigma(a) == a + b == sigma(b))


def main():
    # Equal divisor sums and coprimality do not imply amicability.
    assert gcd(14, 15) == 1 and sigma(14) == sigma(15) == 24
    assert 14 + 15 == 29 and not witness(14, 15)
    # Amicability does not imply coprimality.
    assert sigma(220) == sigma(284) == 504 and gcd(220, 284) == 4
    assert not witness(220, 284)
    # Checking one aliquot direction is not enough even with gcd = 1.
    assert gcd(8, 7) == 1 and sigma(8) - 8 == 7 and sigma(7) - 7 == 1
    assert not witness(8, 7) and not witness(7, 8)
    assert not witness(0, 1) and not witness(-1, 1) and not witness(6, 6)
    # Compare sigma to an independently implemented divisor sieve.
    limit = 100_000
    sums = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            sums[n] += d
    for n in range(1, limit + 1):
        assert sigma(n) == sums[n], n
    pairs = [(a, b) for a in range(1, limit + 1)
             if a < (b := sums[a] - a) <= limit and sums[b] - b == a]
    coprime = [(a, b) for a, b in pairs if gcd(a, b) == 1]
    assert all(witness(a, b) == (gcd(a, b) == 1) for a, b in pairs)
    print(f'sigma cross-checks: {limit}; amicable pairs with both <= {limit}: {len(pairs)}; coprime pairs: {len(coprime)}')
    print('PASS: exact regression tests; finite scope only; conjecture unresolved.')


if __name__ == '__main__':
    main()
