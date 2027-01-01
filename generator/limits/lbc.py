# Lower bound LB_C(k): number of distinct prefix states K∪{q} forced in any class-C certificate.
import sys, math, bisect, subprocess
from fractions import Fraction as Fr
import numpy as np
import gmpy2

def primes_upto(n):
    s=np.ones(n+1,dtype=bool); s[:2]=False; s[4::2]=False
    for i in range(3,int(n**0.5)+1,2):
        if s[i]: s[i*i::2*i]=False
    return np.nonzero(s)[0].tolist()
PR = primes_upto(5_000_000)
def nextp(x):  # smallest prime > x
    return int(gmpy2.next_prime(x))

def sup_prod(q, r, has1):
    """max of prod p/(p-1) over r distinct primes >= q (q prime) containing a prime = 1 mod 4 unless has1."""
    ps=[q]
    while len(ps)<r: ps.append(nextp(ps[-1]))
    if not has1 and all(p%4==3 for p in ps):
        # replace last by smallest prime =1 mod 4 greater than ps[-2] (or than q if r==1)
        base = ps[-2] if r>=2 else q-1
        t=nextp(base)
        while t%4!=1: t=nextp(t)
        ps[-1]=t
    pr=Fr(1)
    for p in ps: pr*=Fr(p,p-1)
    return pr

def P_ok(H, q, r, has1):
    return H*sup_prod(q,r,has1) > 2

def interval(H, r, lo, has1):
    """primes q > lo with q >= A=2/(2-H) and P_ok; returns (first_prime, B) where valid primes are in [first, B) (B = first failing prime)"""
    d = 2-H
    A = Fr(2)/d
    a = max(lo+1, math.ceil(A))
    q0 = int(gmpy2.next_prime(a-1))
    if not P_ok(H,q0,r,has1): return None
    # float estimate of boundary: H*(1+1/(q-1))^r = 2
    Hf=float(H); u=float(d/H)
    est = 1 + 1/math.expm1(math.log1p(u)/r)
    # binary search on integer x: f(x)= P_ok at smallest prime >= x
    lo_x = q0; hi_x = int(est*1.05)+100
    while P_ok(H, int(gmpy2.next_prime(hi_x-1)), r, has1): hi_x = hi_x*2
    # invariant: P at prime>=lo_x true, at prime>=hi_x false
    while hi_x-lo_x>1:
        mid=(lo_x+hi_x)//2
        if P_ok(H,int(gmpy2.next_prime(mid-1)),r,has1): lo_x=mid
        else: hi_x=mid
    B=int(gmpy2.next_prime(hi_x-1))  # first failing prime
    return (q0,B)

def run(k, count_last_with_sieve=True):
    levels=[0]*(k)
    # frontier: list of (H, maxp, has1)
    front=[(Fr(1),2,False)]
    last_intervals=[]
    for j in range(0,k-1):   # extend sets of size j to size j+1, r=k-j
        r=k-j
        newfront=[]
        for (H,mx,has1) in front:
            iv=interval(H,r,mx,has1)
            if iv is None: continue
            q0,B=iv
            if j==k-2:
                last_intervals.append((q0,B))
                continue
            i0=bisect.bisect_left(PR,q0); i1=bisect.bisect_left(PR,B)
            assert B<PR[-1], "extend prime table"
            for q in PR[i0:i1]:
                newfront.append((H*Fr(q,q-1),q,has1 or q%4==1))
        if j<k-2:
            levels[j+1]=len(newfront)
            front=newfront
            print(f"k={k} level {j+1}: {len(newfront)} prefixes", flush=True)
    # count primes in last intervals
    pts=sorted(set([a for a,b in last_intervals]+[b for a,b in last_intervals]))
    inp=f"{len(pts)}\n"+"\n".join(map(str,pts))+"\n"
    out=subprocess.run(["./psieve"],input=inp,capture_output=True,text=True).stdout.split()
    pi=dict(zip(pts,map(int,out)))
    tot=0; best=(0,None)
    for a,b in last_intervals:
        c=pi[b]-pi[a]; tot+=c
        if c>best[0]: best=(c,(a,b))
    levels[k-1]=tot
    print(f"k={k} level {k-1}: {tot} (from {len(last_intervals)} intervals; largest {best})")
    print(f"k={k} LB_C total = {sum(levels)}  levels={levels[1:]}")
    return levels

if __name__=="__main__":
    for k in map(int,sys.argv[1:]):
        run(k)
