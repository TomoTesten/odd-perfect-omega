# Fast float semi-analytic estimate of LB_C(k) (levels <= k-3 enumerated exactly).
import sys, math, bisect
from fractions import Fraction as Fr
import gmpy2
from scipy.special import expi
from scipy.integrate import quad
sys.path.insert(0,'.')
from lbc import interval, PR
def li(x): return expi(math.log(x))
def C_last_d(d):   # d = 2-H (float), r=2: primes in [2/d, B), B=1+1/(sqrt(2/H)-1)
    H=2-d; A=2/d
    s=math.sqrt(2/H)-1
    # sqrt(2/H)-1 ~ d/4; compute robustly: 2/H-1 = d/H ; sqrt(1+u)-1 = u/(sqrt(1+u)+1)
    u=d/H; s=u/(math.sqrt(1+u)+1)
    B=1+1/s
    return li(B)-li(A)
def S_mid(H,r,lo,has1,M=20):
    iv=interval(H,r,lo,has1)
    if iv is None: return 0.0
    a,B=iv
    d=float(2-H); A=2/d
    tot=0.0; q=a; n=0
    while q<B and n<M:
        dq=float(2-H*Fr(q,q-1)); tot+=C_last_d(dq); n+=1; q=int(gmpy2.next_prime(q))
    if q<B:
        f=lambda x: C_last_d(d*(x-A)/(x-1))/math.log(x)
        pts=[q]; x=q
        while x*2<B: x*=2; pts.append(x)
        pts.append(B)
        for i in range(len(pts)-1):
            tot+=quad(f,pts[i],pts[i+1],limit=200)[0]
    return tot
def run(k):
    front=[(Fr(1),2,False)]; exact=0
    for j in range(0,k-3):
        r=k-j; nf=[]
        for (H,mx,h1) in front:
            iv=interval(H,r,mx,h1)
            if iv is None: continue
            a,B=iv
            i0=bisect.bisect_left(PR,a); i1=bisect.bisect_left(PR,B)
            assert B<PR[-1]
            for q in PR[i0:i1]: nf.append((H*Fr(q,q-1),q,h1 or q%4==1))
        front=nf; exact+=len(nf)
    tot=0.0; lvl=0.0; top=[]
    for (H,mx,h1) in front:
        s=S_mid(H,3,mx,h1); tot+=s
        iv=interval(H,3,mx,h1)
        if iv: lvl+=li(iv[1])-li(iv[0])
        top.append((s,mx,float(2-H)))
    top.sort(reverse=True)
    print(f"k={k}: exact levels<=k-3: {exact}; level k-2 ~{lvl:.4e}; level k-1 ~{tot:.4e}; total ~{tot+lvl+exact:.4e}")
    print("  top contributors (S, last prime of K_{k-3}, 2-H):",[(f"{s:.3e}",m,f"{d:.3e}") for s,m,d in top[:6]])
    print("  share of top-1: %.3f, top-10: %.3f"%(top[0][0]/tot, sum(t[0] for t in top[:10])/tot))
if __name__=="__main__":
    for k in map(int,sys.argv[1:]): run(k)
