"""Cross-check the raw trajectory, candidate peak, and shortcut excess."""
from collections import Counter
import random


def verify(k, factor, stats, raw_start=False):
    y = factor * 3**k + 1
    cap = 3 * factor * 4**k + 4
    net = peak = 0
    while y != 1:
        if y % 2:
            y = 3 * y + 1
            net += 1
        else:
            net -= 1
        assert y <= cap
        y //= 2
        peak = max(peak, net)
    peak = max(peak, net + 1)
    if peak > 7 * ((k - 2) // 10):
        stats["failures"] += 1
        stats["last_k"] = max(k, stats["last_k"])
    stats["peak"] = max(stats["peak"], peak)
    if raw_start:
        n = 2 * k + (factor == 2)
        x = 2**n + 1
        maximum = x
        while x != 1:
            x = x // 2 if x % 2 == 0 else 3 * x + 1
            maximum = max(maximum, x)
        assert maximum == cap


if __name__ == "__main__":
    stats = Counter()
    for k in range(6, 501):
        for factor in (1, 2):
            verify(k, factor, stats, raw_start=True)
    print("k=6..500", dict(stats))
    assert (stats["failures"], stats["last_k"]) == (46, 89)
    samples = sorted(random.Random(87970).sample(range(501, 16001), 24))
    for k in samples:
        for factor in (1, 2):
            verify(k, factor, stats)
    assert (stats["failures"], stats["last_k"]) == (46, 89)
    print("48 further tails verified individually")
