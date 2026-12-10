"""Cross-check a small census by a single-step walk and replay every reported cycle."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import argparse

def step(k,x):
    return (3*x-k)//2 if x%2 else x//2

def reference(k,limit):
    handled=set()
    cycles={}
    for seed in range(k+1,limit+1):
        x=seed
        path={}
        while x>k and x not in handled and x not in path:
            path[x]=len(path)
            x=step(k,x)
        if x in path:
            loop=list(path)[path[x]:]
            m=min(loop)
            if m<=limit and gcd(m,k)==1:
                cycles[m]=(sum(t%2 for t in loop),len(loop))
        handled.update(path)
    return cycles

def check(log,control):
    results={}
    exceptional={}
    finished=set()
    for line in log.read_text().splitlines():
        kind,k,*tail=line.split()
        k=int(k)
        if k in finished: raise ValueError(f'Repeated completed parameter {k}')
        if kind=='large':
            seed,=map(int,tail)
            x=seed
            for _ in range(100000):
                x=step(k,x)
                if x<seed: break
            else: raise ValueError(f'Unresolved trajectory: {line}')
            exceptional[k]=exceptional.get(k,0)+1
            continue
        records=results.setdefault(k,{})
        if kind=='cycle':
            seed,odds,period=map(int,tail)
            assert gcd(k,seed)==1 and seed>k and seed not in records
            x,odd=seed,0
            for j in range(1,period+1):
                assert x>=seed
                odd+=x%2
                x=step(k,x)
                assert (j==period)==(x==seed)
            assert odd==odds
            records[seed]=(odds,period)
        elif kind=='end':
            limit,classes,tested,large,other=map(int,tail)
            assert classes==2114 and large==exceptional.get(k,0) and tested>0
            finished.add(k)
            if control: assert reference(k,limit)==records
            ratios={Fraction(a,p) for a,p in records.values()}
            if k>1 and len(ratios)>1:
                raise RuntimeError(f'Counterexample at {k}: {records}')
        else: raise ValueError(line)
    assert finished==set(results)
    return results

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--control',action='store_true')
    parser.add_argument('logs',nargs='+',type=Path)
    args=parser.parse_args()
    for path in args.logs:
        rows=check(path,args.control)
        print(path.name,len(rows),sum(map(len,rows.values())))
