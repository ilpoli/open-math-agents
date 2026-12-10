"""Check the common period range independently using only integer products."""
import csv
from fractions import Fraction
from pathlib import Path
import sys

def verify(table, stop):
    with table.open() as f:
        rows=[(int(r['k']),int(r['minimum_bound'])) for r in csv.DictReader(f,delimiter='\t')]
    assert rows and len(set(k for k,_ in rows))==len(rows)
    assert all(2*stop*k<3*b for k,b in rows)
    # Product over a odd terms is above 3^a * (1 - a*k/(3B)).
    # This exceeds 3^a/2, so the sole possible power of two is at its bit length minus one.
    power=1
    close=0
    exact=0
    dominant=max(rows,key=lambda pair: Fraction(*pair))
    for a in range(1,stop):
        power*=3
        period=power.bit_length()-1
        if period>=stop: break
        gap3=3*(power-(1<<period))
        if gap3*dominant[1]>=a*dominant[0]*power: continue
        for k,b in rows:
            if gap3*b>=a*k*power:continue
            close+=1
            if pow(2,period,k)!=power%k:continue
            exact+=1
            assert (1<<period)*b**a <= (3*b-k)**a,(k,b,a,period)
    print(f'{len(rows)} parameters; periods < {stop}; {close} close pairs; {exact} exact power comparisons')

if __name__=='__main__':
    verify(Path(sys.argv[1]),int(sys.argv[2]))
