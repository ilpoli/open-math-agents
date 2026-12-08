import argparse
import math
import re
from collections import Counter
from fractions import Fraction
from pathlib import Path


PRIME_LIMIT = 1_000_000


def divisors_through(limit):
    divisors = [[] for _ in range(limit + 1)]
    for d in range(1, limit + 1):
        for multiple in range(d, limit + 1, d):
            divisors[multiple].append(d)
    return divisors


def least_factors(limit):
    result = list(range(limit + 1))
    for p in range(2, math.isqrt(limit) + 1):
        if result[p] == p:
            for i in range(p * p, limit + 1, p):
                if result[i] == i:
                    result[i] = p
    return result


def prime_divisors(n, factors):
    while n > 1:
        p = factors[n]
        yield p
        while n % p == 0:
            n //= p


def prime_u64(n):
    odd = n - 1
    shifts = (odd & -odd).bit_length() - 1
    odd >>= shifts
    for base in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        base %= n
        if base == 0:
            continue
        value = pow(base, odd, n)
        if value in (1, n - 1):
            continue
        for _ in range(shifts - 1):
            value = value * value % n
            if value == n - 1:
                break
        else:
            return False
    return True


def known_primes(limit, divisors, factors):
    known = [set() for _ in range(limit + 1)]
    for p in range(3, PRIME_LIMIT, 2):
        if factors[p] == p:
            order = p - 1
            for q in prime_divisors(order, factors):
                while order % q == 0 and pow(2, order // q, p) == 1:
                    order //= q
            if order <= limit:
                known[order].add(p)
    table = Path(__file__).with_name('mersenne-factors.txt')
    for line in table.read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        exponent, _, tokens = line.partition(':')
        exponent = int(exponent)
        if exponent > limit:
            break
        product = 1
        for token in tokens.strip().replace('\\', '').replace(' ', '').split('.'):
            p = int(token.lstrip('C'))
            product *= p
            if token.startswith('C') or p <= PRIME_LIMIT:
                continue
            order = next(d for d in divisors[exponent] if pow(2, d, p) == 1)
            known[order].add(p)
        assert product == (1 << exponent) - 1, exponent
    cunningham = Path(__file__).with_name('cunningham-2026-11-29.txt')
    multiplier = None
    exponent = None
    for line in cunningham.read_text().splitlines():
        heading = re.match(r'^\s*Table (\S+)', line)
        if heading:
            section = heading[1]
            if not section.startswith('2'):
                break
            multiplier = 1 if section == '2-' else 2
            exponent = None
            continue
        row = re.match(r'^\s*(\d+)[LM]?(\s+.*)$', line)
        if row and row[1].isdigit() and len(row[1]) <= 4 and multiplier is not None:
            exponent = int(row[1]) * multiplier
            line = row[2]
        if exponent is None or exponent > limit:
            continue
        line = re.sub(r'\([^)]*\)', '', line)
        for token in re.findall(r'(?<![A-Z\d])\d{7,}', line):
            p = int(token)
            # Ignore formatting fragments, listed composite cofactors and labels.
            # An intact explicit prime from the table divides this Mersenne number.
            if p >= 2**64 or p % 2 == 0 or pow(2, exponent, p) != 1 or not prime_u64(p):
                continue
            order = next(d for d in divisors[exponent] if pow(2, d, p) == 1)
            known[order].add(p)
    return known


def prime_count_bounds(limit, divisors, known):
    cyclotomic = [1] * (limit + 1)
    unknown = [0] * (limit + 1)
    for d in range(1, limit + 1):
        value = (1 << d) - 1
        for small in divisors[d][:-1]:
            value, rem = divmod(value, cyclotomic[small])
            assert rem == 0
        cyclotomic[d] = value
        for p in known[d]:
            assert value % p == 0
            while value % p == 0:
                value //= p
        # Any remaining prime of exact order d is greater than PRIME_LIMIT,
        # and equals 1 modulo d. Other residual factors only increase value.
        first = ((PRIME_LIMIT - 1) // d + 1) * d + 1
        while value >= first:
            value //= first
            first += d
            unknown[d] += 1
    return [len(row) + missing for row, missing in zip(known, unknown)], unknown


def prime_power_subperiods(period, factors):
    for p in prime_divisors(period, factors):
        yield p, period // p


def find_unresolved(limit, divisors, factors, counts):
    statuses = Counter()
    unresolved = []
    for period in range(1, limit + 1):
        for p, subperiod in prime_power_subperiods(period, factors):
            if sum(counts[d] for d in divisors[period] if subperiod % d) < p:
                statuses['strip to subperiod'] += 1
                break
        else:
            if sum(Fraction(counts[d], d) for d in divisors[period]) < 1:
                statuses['density below one'] += 1
            else:
                unresolved.append(period)
    return statuses, unresolved


def test_known_probes(period, divisors, known, unknown):
    probes = sorted(q for d in divisors[period] for q in known[d])
    modulus = (1 << period) - 1
    powers = [1 << r for r in range(period)]
    survivors = []
    slowest = (0, 0, 0)
    for probe in probes:
        for j, power in enumerate(powers):
            candidate = probe + power
            for r, witness in enumerate(powers):
                if math.gcd(candidate - witness, modulus) == 1:
                    slowest = max(slowest, (r, probe, j))
                    break
            else:
                survivors.append((probe, j))
    return len(probes) * period, survivors, slowest, sum(unknown[d] for d in divisors[period])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('limit', type=int)
    parser.add_argument('--probe', action='store_true')
    args = parser.parse_args()
    divisors = divisors_through(args.limit)
    factors = least_factors(max(args.limit, PRIME_LIMIT))
    known = known_primes(args.limit, divisors, factors)
    counts, unknown = prime_count_bounds(args.limit, divisors, known)
    initial_status, initial = find_unresolved(min(1200, args.limit), divisors, factors, counts)
    statuses, unresolved = find_unresolved(args.limit, divisors, factors, counts)
    print('through 1200:', initial_status, len(initial), flush=True)
    print(f'through {args.limit}:', statuses, len(unresolved), flush=True)
    print('new periods requiring tests:', len([p for p in unresolved if p > 1200]), flush=True)
    if args.probe:
        total, fully_factored, hard = 0, 0, 0
        for period in unresolved:
            if period > 1200:
                trials, survivors, slowest, missing = test_known_probes(period, divisors, known, unknown)
                total += trials
                fully_factored += missing == 0 and not survivors
                hard = max(hard, slowest[0])
                print(period, trials, survivors, slowest, missing, flush=True)
        print('total probes, fully resolved additional periods, largest first witness:',
              total, fully_factored, hard, flush=True)


if __name__ == '__main__':
    main()
