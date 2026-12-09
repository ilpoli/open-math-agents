"""Find every possible two-divisor count within the stated bounds."""
from functools import lru_cache
from math import gcd,prod
from pathlib import Path
import json


p=79
U=1<<96
primes=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73)
def floors(n,a,b):
    # sum_{i=1}^n floor(i*a/b), via Euclidean reciprocity
    v=0;n+=1;c=0
    while True:
        t,a=divmod(a,b);v+=n*(n-1)//2*t
        t,c=divmod(c,b);v+=n*t
        y=a*n+c
        if y<b:return v
        n,c=divmod(y,b);a,b=b,a
def ceildiv(x,y):return -(-x//y)
S=1<<144
@lru_cache(None)
def log_series(a,b):
    # 2 atanh(a/b), 0 <= a/b <= 1/3. Directed integer arithmetic.
    assert 0<=3*a<=b
    lo=a*S//b;hi=ceildiv(a*S,b)
    lo2=lo*lo//S;hi2=ceildiv(hi*hi,S)
    total_lo=total_hi=0
    for j in range(54):
        total_lo+=lo//(2*j+1)
        total_hi+=ceildiv(hi,2*j+1)
        lo=lo*lo2//S;hi=ceildiv(hi*hi2,S)
    # Omitted tail <= 2*(1/3)^109/(1-1/9), below one scaled unit.
    assert 18*S<8*3**109
    return 2*total_lo,2*total_hi+1
@lru_cache(None)
def log_bounds(k):
    exp=k.bit_length()-1;unit=1<<exp
    lo,hi=log_series(k-unit,k+unit)
    l2,h2=log_series(1,3)
    return (lo+exp*l2)*U//S,ceildiv((hi+exp*h2)*U,S)

def smooth(x):
    for r in primes:
        while x%r==0:x//=r
    return x==1
def count_vectors(M,N,cap):
    results=[];pairs=0
    large=[e for e in range(p+1,cap+1,2) if smooth(e)]
    for d in range(2,p,2):
        for e in large:
            pairs+=1
            lo=log_bounds(p)[0]-log_bounds(d)[1]
            denhi=log_bounds(e)[1]-log_bounds(d)[0]
            hi=log_bounds(p*M+1)[1]-log_bounds(M)[0]-log_bounds(d)[0]
            denlo=log_bounds(e)[0]-log_bounds(d)[1]
            def count(n):return floors(n,hi,denlo)-floors(n,lo,denhi)
            def divide(l,r,cl,cr):
                if cl==cr:return
                if l+1==r:
                    for q in range(r*lo//denhi+1,r*hi//denlo+1):
                        if not 0<q<r or gcd(q,r)!=1:continue
                        results.append((d,e,r,q))
                    return
                m=(l+r)//2;cm=count(m)
                divide(l,m,cl,cm);divide(m,r,cm,cr)
            divide(0,N,0,count(N))
    return pairs,results


def replay(m,d,e,limit,p,primorial):
 def rough(x): return gcd(x,primorial)==1
 if not rough(m):return None
 x=m
 for t in range(1,limit+1):
  z=p*x+1
  # The successor must be rough. At most one of these divisions can qualify.
  if z%d==0 and rough(z//d):x=z//d
  elif z%e==0 and rough(z//e):x=z//e
  else:return None
  if x<m:return None
  if x==m:return t
 return None
def scan(row,lower,limit,p=79,primorial=prod((*primes,79))):
 d,e,L,q=row
 gap=(L-q)*log_bounds(d)[0]+q*log_bounds(e)[0]-L*log_bounds(p)[1]
 if gap<=0:raise ValueError('Insufficient logarithm precision')
 hi=L*U//(p*gap)
 stack=[(1,0,1,0)];seen=0;nodes=0
 while stack:
  E,r,A,B=stack.pop()
  lo_index=(lower-r)//E+1
  high_index=(hi-r)//E
  if high_index<lo_index:continue
  if max((A-E)*lo_index+B-r,(A-E)*high_index+B-r)<0:continue
  nodes+=1
  if high_index-lo_index<8:
   for j in range(lo_index,high_index+1):
    m=E*j+r;seen+=1
    t=replay(m,d,e,limit,p,primorial)
    if t:
     return hi,seen,nodes,(m,t)
   continue
  for f in (d,e):
   t0=(-(p*B+1)*pow(p*A,-1,f))%f
   stack.append((E*f,r+E*t0,p*A,(p*(A*t0+B)+1)//f))
 return hi,seen,nodes,None

def minimum_ceiling(length, product):
    def feasible(m):
        return (79*m+1)**length >= product*m**length
    lo,hi=0,1
    while feasible(hi): hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if feasible(mid): lo=mid
        else: hi=mid
    return lo

def main():
    import argparse
    from math import isqrt
    from subprocess import check_output
    arg=argparse.ArgumentParser()
    arg.add_argument('--nearest',required=True)
    arg.add_argument('--minimum',type=int,default=25321568646)
    arg.add_argument('--length',type=int,default=65536)
    arg.add_argument('--divisor',type=int,default=100000)
    opt=arg.parse_args()
    assert all(floors(n,a,b)==sum(k*a//b for k in range(1,n+1)) for n in range(9)
               for a in range(1,16) for b in range(1,12))
    # For 5x+1 with twos removed, 13 -> 33 -> 83 -> 13 uses 2,2,32.
    assert scan((2,32,3,1),12,3,5,2)[-1]==(13,3)
    for n in range(1,19):
        threshold=79**n//2**n
        b=int(check_output([opt.nearest,str(threshold),str(isqrt(2*threshold+2))]))
        assert smooth(b) and b*2**n>79**n
        print('multiplications, smooth product, maximum minimum:',n,b*2**n,minimum_ceiling(n,b*2**n))
    pairs,rows=count_vectors(opt.minimum,opt.length,opt.divisor)
    candidates=nodes=0
    for row in rows:
        bound,tested,visited,cycle=scan(row,opt.minimum,opt.length)
        if cycle: raise ValueError(('cycle',row,cycle))
        candidates+=tested;nodes+=visited
    print('pairs, candidate ratios, residue classes visited, seeds replayed:',pairs,len(rows),nodes,candidates)

if __name__=='__main__':main()
