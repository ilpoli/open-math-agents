"""Cross-check the sieve against the signed map, using arbitrary-size integers."""
from random import Random


def raw(x):
    return 3*x+1 if x % 2 else -(x//2)


def shortcut(x):
    y = raw(x)
    return raw(y) if x % 2 else y


def pair(n):
    return shortcut(shortcut(n))


def normalized(m):
    q, r = divmod(m, 4)
    return (3*q, q, 9*q+5, 3*q+2)[r]


def normalized_raw(m):
    n = pair(3*m+1)
    assert n > 0 and n%3 == 1
    return (n-1)//3


def check_sieve():
    block = 4**9
    table = []
    first = {}
    easy = 0
    for r in range(block):
        a, b = 1, r
        drop = False
        for j in range(1,10):
            # Two evaluations of the original map give the intercept and slope.
            c = normalized_raw(b)
            g = normalized_raw(b+4)-c
            a, b = a*g, c
            slope = a*4**(9-j)
            drop |= slope <= block and slope+b < block+r
        table.append((a,b))
        if drop or (a,b) in first:
            easy += 1
        first.setdefault((a,b),r)
    assert block-easy == 8320
    rng = Random(386885)
    for _ in range(5000):
        m = rng.randrange(1,2**70)
        q,r = divmod(m,block)
        a,b = table[r]
        expected = m
        for _ in range(9):
            expected = normalized_raw(expected)
        assert expected == a*q+b


def check_signed():
    good = {1}
    for size in range(1,500001):
        for start in [-size,size]:
            path = []
            x = start
            while x not in good:
                assert x != 0 and len(path) < 10000
                path.append(x)
                x = raw(x)
            good.update(path)
    print("Both signs through 500000 reached 1 by the original recurrence.")


if __name__ == "__main__":
    check_sieve()
    print("All 262144 sieve residues reconstructed from raw steps, 5000 large inputs checked.")
    check_signed()
