from math import isqrt
from sys import argv

def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))

def raw(n):
    if n % 2 == 0:
        return n // 2
    if prime(n):
        return 3*n + 1
    return n - 1

def replay(seed, finish=False):
    x = seed
    peak = x
    raw_steps = jumps = 0
    while (x >= seed if not finish else x != 1):
        odd = x % 2
        x = raw(x)
        raw_steps += 1
        peak = max(peak, x)
        if odd:
            assert x % 2 == 0
            x = raw(x)
            raw_steps += 1
        jumps += 1
        assert jumps < 10000
    return jumps, raw_steps, peak, x

if __name__ == '__main__':
    if len(argv) > 1:
        for seed in map(int, argv[1:]):
            print(seed, 'first descent', replay(seed), 'to one', replay(seed, True))
    else:
        bound = 100000
        # The direct recurrence here does not apply the pair filter.
        done = {1}
        for seed in range(2, bound+1):
            x = seed
            seen = set()
            while x not in done:
                assert x > 0 and x not in seen
                seen.add(x)
                x = raw(x)
            done.update(seen)
        pairs = [p for p in range(3,bound+1,4) if prime(p) and prime((3*p+1)//2)]
        print('pairs',len(pairs),'all starts reached one',bound)
        print('longest first descent',max((replay(p)[0],p) for p in pairs))
        print('largest raw peak',max((replay(p)[2],p) for p in pairs))
