"""Certified lower bounds on the period of a positive primitive cycle missed by the census."""
import argparse
from check import check
from pathlib import Path

LOW, LD = 50508, 31867
HIGH, HD = 125743, 79335

def first_possible(k, bound, max_odds):
    assert 0 < 100*k < bound
    # The inequality ln(2) > 56/81 from the atanh series bounds the loss in log base two.
    num, den = LOW*(2*bound) - LD*k, LD*(2*bound)
    power3 = 1
    for a in range(1, max_odds+1):
        power3 = power3*3 % k
        first = num*a//den + 1
        last = (HIGH*a-1)//HD
        for period in range(first, last+1):
            if pow(2, period, k) == power3:
                return a, period
    raise ValueError(f'No admissible shape in the chosen search range for {k}')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('logs', type=Path, nargs='+')
    args = parser.parse_args()
    assert 2**LOW < 3**LD and 3**HD < 2**HIGH
    print('k\tminimum_bound\tprimitive_cycles\tobserved_ratios\tnew_period_lower_bound')
    records = {}
    from fractions import Fraction
    for log in args.logs:
        check(log,False)
        rows={}
        for line in log.read_text().splitlines():
            kind,k,*rest=line.split()
            k=int(k)
            if kind=='large': continue
            if kind=='cycle':
                x,a,p=map(int,rest)
                rows.setdefault(k,{})[x]=Fraction(a,p)
            elif kind=='end':
                bound,classes,tested,large,other=map(int,rest)
                assert classes==2114 and tested>0
                if k not in records or bound>records[k][0]:
                    records[k]=(bound,rows.get(k,{}))
            else: raise ValueError(line)
    for k,(bound,cycles) in sorted(records.items()):
        a,period=first_possible(k,bound,5_000_000)
        # Later odd counts might also fit a smaller period if the window widens.
        # The lower endpoint increases with a; clip at its floor for a+1.
        later_min=(LOW*(2*bound)-LD*k)*(a+1)//(LD*(2*bound))+1
        print(k,bound,len(cycles),','.join(map(str,sorted(set(cycles.values())))) or '-',min(period,later_min),sep='\t')

if __name__=='__main__': main()
