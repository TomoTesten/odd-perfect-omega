# Rigorous single-configuration lower bounds for k=8,9,10 and semi-analytic estimates of LB_C(k).
from fractions import Fraction as Fr
import gmpy2, math
from mpmath import mp, li, log, mpf
mp.dps=160
K=[3,5,17,257,65537]
H=Fr(1)
for p in K: H*=Fr(p,p-1)
chain=list(K); Hs=[H]
for j in range(6,9):
    d=2-Hs[-1]; A=2/d
    q=int(gmpy2.next_prime(math.floor(A)-1 if A.denominator!=1 else int(A)-1))
    while Hs[-1]*Fr(q,q-1)>=2: q=int(gmpy2.next_prime(q))
    chain.append(q); Hs.append(Hs[-1]*Fr(q,q-1))
def interval_r2(H):
    d=2-H; A=2/d
    a=int(gmpy2.next_prime(math.ceil(A)-1))
    # B: first prime q with H*q/(q-1)*q1/(q1-1) <= 2, q1=nextprime(q); estimate then refine
    Hf=mpf(H.numerator)/mpf(H.denominator)
    est=int(1+1/(mp.sqrt(2/Hf)-1))
    def ok(q):
        q1=int(gmpy2.next_prime(q)); return H*Fr(q,q-1)*Fr(q1,q1-1)>2
    lo=est-100000; hi=est+100000
    lo=int(gmpy2.next_prime(lo)); 
    assert ok(lo) and not ok(int(gmpy2.next_prime(hi)))
    while hi-lo>1:
        mid=(lo+hi)//2; qm=int(gmpy2.next_prime(mid-1))
        if ok(qm): lo=mid
        else: hi=mid
    B=int(gmpy2.next_prime(hi-1))
    return a,B
for idx,k in [(5,7),(6,8),(7,9),(8,10)]:
    Hk=Hs[idx-5]; a,B=interval_r2(Hk)
    # rigorous: pi(B-1)-pi(a-1) >= pi(B-1) - pi(a)  ; RS62: pi(x) > x/ln x (x>=17), pi(x) < 1.25506 x/ln x (x>1)
    x2=mpf(B-1); x1=mpf(a)
    rig = x2/log(x2) - mpf('1.25506')*x1/log(x1)
    est = li(x2)-li(x1)
    print(f"k={k}: K = first {idx} primes of chain {chain[:idx][-1]} ; interval [{a}, {B})  ~ [{float(a):.4e},{float(B):.4e}); primes rigorous > {float(rig):.3e}, li-estimate {float(est):.4e}")
print("chain:",chain)
