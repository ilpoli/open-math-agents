"""Enumerate compressed Fibonacci-Collatz return words by exact divisibility."""
from collections import Counter
from itertools import product
from math import gcd
import sys


def inverse(q, sign):
    return 1, 4+(sign-2)*q, 1, 4-2*q


def multiply(x, y):
    a,b,c,d=x
    e,f,g,h=y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def matrix(qs, signs):
    m=(1,0,0,1)
    for q, sign in zip(qs, signs):
        m=multiply(m,inverse(q,sign))
    return m


def equation(qs, signs):
    a,b,c,d=matrix(qs,signs)
    return (a-1)*(d-1)-b*c


def check(qs, signs):
    a,b,c,d=matrix(qs,signs)
    x,y=(b,1-a) if (a,b)!=(1,0) else (1-d,c)
    if x==y==0:
        raise ValueError("identity matrix")
    if y<0: x,y=-x,-y
    g=gcd(x,y)
    x,y=x//g,y//g
    if min(x,y)<=0 or (x*y)%2!=1: return None
    seed=x,y
    for q,sign in zip(qs,signs):
        v,r=divmod(sign*(x-y),q)
        if r or v<=0 or v%2!=1: return None
        x,y=y+(2*q-4)*v,v
    assert (x,y)==seed
    return seed


def corner(qs, signs, infinite):
    """Leading mixed coefficient for slots taken to infinity."""
    m=(1,0,0,1)
    determinant=1
    for i,(q,sign) in enumerate(zip(qs,signs)):
        if i in infinite:
            m=multiply(m,(0,sign-2,0,-2))
            determinant *= -sign
        else:
            m=multiply(m,inverse(q,sign))
            determinant *= -sign*q
    return (0 if infinite else 1)-m[0]-m[3]+determinant


def box_excluded(qs, signs, holes, threshold):
    # F divided by the product of unknown scales is multiaffine in their reciprocals.
    # The all-finite corner has positive interpolation weight for every finite choice.
    values=[q or threshold for q in qs]
    first=equation(values,signs)
    if first==0: return False
    for switches in product([False,True],repeat=len(holes)):
        subset={i for i,yes in zip(holes,switches) if yes}
        if corner(values,signs,subset)*first<0: return False
    return True


def search(length):
    stats=Counter()
    degeneracies=[]
    def visit(qs, signs, min_exp, last):
        holes=[i for i,q in enumerate(qs) if q==0]
        c=equation(qs,signs)
        stats['nodes']+=1
        if not holes:
            if c==0:
                stats['roots']+=1
                seed=check(qs,signs)
                if seed:
                    print("CYCLE",seed,qs,signs,flush=True)
                    stats['cycles']+=1
            return
        if len(holes)==1:
            i=holes[0]
            qs[i]=1; slope=equation(qs,signs)-c;qs[i]=0
            if slope:
                q,r=divmod(-c,slope)
                if r or q<=0 or (q & (q-1)): return
                e=q.bit_length()-1
                if (e,i)<=(min_exp,last): return
                qs[i]=q
                visit(qs,signs,e,i)
                qs[i]=0
                return
            if c: return
        if c:
            bound=(c & -c).bit_length()-1
        else:
            for upper in range(min_exp,min_exp+32):
                if box_excluded(qs,signs,holes,1<<upper):
                    bound=upper-1
                    stats['box_prunes']+=1
                    break
            else:
                stats['unresolved']+=1
                if len(degeneracies)<5: degeneracies.append((qs[:],signs[:]))
                return
        for e in range(min_exp,bound+1):
            for i in holes:
                if e==min_exp and i<=last: continue
                qs[i]=1<<e
                visit(qs,signs,e,i)
                qs[i]=0
    for lows in product([0,2],repeat=length):
        count=lows.count(2)
        if not count or count%2 or count==length: continue
        if any(lows[i:]+lows[:i]<lows for i in range(1,length)): continue
        choices=[(-1,1) if lows[i-1]==2 else (1,) for i in range(length)]
        for signs in product(*choices):
            stats['patterns']+=1
            visit(list(lows),signs,2,-1)
    print(length,dict(stats),degeneracies,flush=True)

if __name__=='__main__':
    assert all(check([4]*length,[1]*length)==(5,1) for length in range(1,11))
    for l in range(int(sys.argv[1]),int(sys.argv[2])+1):
        search(l)
