"""Replay record paths and compare literal greedy digits to the integer-root formula."""
from bisect import bisect_right
from math import isqrt
from random import Random

weights = [2, 1, 3, 4]
while weights[-1].bit_length() < 520:
    weights.append(weights[-1] + weights[-2])


def digits(n):
    out = []
    while n >= 3:
        i = bisect_right(weights, n, lo=2) - 1
        out.append(i)
        n -= weights[i]
    if n:
        out.append(1 if n == 1 else 0)
    return out


def literal(n):
    inds = digits(n)
    if 0 not in inds:
        shifted = [i - 1 for i in inds]
        m = sum(weights[i] for i in shifted)
        if digits(m) == shifted:
            return m
    return 2 * n


def quadratic(n):
    t = isqrt((n + 2)**2 // 5)
    t -= (t - n) % 2
    if 5*(t + 2)**2 < (n + 6)**2 and (n + 1)**2 < 5*(t + 1)**2:
        return (5*t - n)//2
    return 2*n


rng = Random(399721)
for x in range(1, 100001):
    assert literal(x) == quadratic(x)
for bits in range(1, 513):
    for _ in range(24):
        x = rng.getrandbits(bits) + 1
        assert literal(x) == quadratic(x)
for seed in (1, 5, 23, 70, 88222270, 465756584, 1153005623, 1917491770):
    x = seed
    seen = {}
    while x not in seen:
        seen[x] = len(seen)
        y = literal(x)
        assert y == quadratic(x)
        x = y
    targets = (5, 70) if seed%5 == 0 else (2, 23)
    hits = [seen[z] for z in targets if z in seen]
    assert hits
    print(seed, "first target", min(hits), "period", len(seen) - seen[x], "peak", max(seen))
