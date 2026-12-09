"""Certify a lower period bound conditional on the finite descent range."""
from fractions import Fraction
from sys import argv


def log_bounds(n, terms=80):
    z = Fraction(n-1, n+1)
    result = sum(2 * z**(2*i+1) / (2*i+1) for i in range(terms))
    remainder = 2 * z**(2*terms+1) / ((2*terms+1)*(1-z*z))
    return result, result+remainder


def certificate(last_m):
    # Positive entries on a nontrivial cycle have n=3m+1 with m>last_m.
    minimum = 3*last_m+4
    log2lo, log2hi = log_bounds(2)
    log3lo, log3hi = log_bounds(3)
    low = (2*log2lo - Fraction(1,3*minimum)) / log3hi
    high = (2*log2hi + Fraction(2,3*minimum-2)) / log3lo
    left, right = Fraction(1), Fraction(2)
    assert left < low < high < right
    while True:
        p = left.numerator + right.numerator
        q = left.denominator + right.denominator
        mid = Fraction(p,q)
        if mid < low:
            left = mid
        elif mid > high:
            right = mid
        else:
            break
    assert left < low and high < right
    assert right.numerator*left.denominator-left.numerator*right.denominator == 1
    print(f"m through {last_m}, minimum positive paired entry {minimum}")
    print(f"odd/paired period strictly between {left} and {right}")
    print(f"at least {p} odd inputs, {q} paired steps, {2*q} shortcut steps, {2*q+p} original steps")
    return p,q


if __name__ == "__main__":
    certificate(int(argv[1]))
