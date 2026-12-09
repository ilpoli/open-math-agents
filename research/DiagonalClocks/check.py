"""Finite consistency checks for the A066861 fixed-depth argument."""
from collections import Counter


def step(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def fixed_depth(target, steps, odds):
    """Odd inverse words with the specified total valuation."""
    if odds == 0:
        return {target} if steps == 0 else set()
    leaves = set()
    for exponent in range(1, steps - odds + 2):
        numerator = (target << exponent) - 1
        if numerator % 3 == 0:
            leaves.update(fixed_depth(numerator // 3, steps - exponent, odds - 1))
    return leaves


def check():
    boxes = 0
    nonempty = 0
    for target in range(1, 26, 2):
        for depth in range(1, 12):
            counts = Counter()
            forward = {}
            for x in range(1, (target << depth) + 1, 2):
                y, odds = x, 0
                for _ in range(depth):
                    odds += y % 2
                    y = step(y)
                if y == target:
                    counts[odds] += 1
                    forward.setdefault(odds, set()).add(x)
            for odds in range(1, depth + 1):
                leaves = fixed_depth(target, depth, odds)
                assert leaves == forward.get(odds, set())
                assert len(leaves) == counts[odds]
                assert all(x * 3**odds < target << depth for x in leaves)
                boxes += 1
                nonempty += bool(leaves)
    for k in range(1, 100001):
        y = k
        for h in range(1, 33):
            y = step(y)
            assert y != k + h or k <= 4**h
    print(f"{boxes} inverse-word boxes, {nonempty} nonempty; 3200000 clock-gap checks")


if __name__ == "__main__":
    check()
