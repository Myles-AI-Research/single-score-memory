"""Finite rational and integer checks independent of the article's asymptotics."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import prod
import random
def decode(z,t):
    if z==t or z==-t: return None
    return int(z>t)-int(z< -t)
def add(M,c,a):
    return tuple(x+c*y for x,y in zip(M,a))
def dot(a,b): return sum(x*y for x,y in zip(a,b))

def actual(A,B,s,t,e):
    # Integer coordinates in units of 1/5. A score is in units of 1/25.
    n=len(A)
    count=reads=0
    for y in product([-1,0,1],repeat=n):
        support=[i for i,v in enumerate(y) if v]
        if len(support)>s: continue
        for seq in permutations(support):
            count+=1
            M=(0,)*len(A[0])
            now=[0]*n
            for i in (None,)+seq:
                if i is not None:
                    old=decode(dot(M,B[i][0])+e,t)
                    if old!=now[i]: return False,count,reads
                    M=add(M,y[i]-old,A[i])
                    now[i]=y[i]
                for j,(a,views) in enumerate(zip(A,B)):
                    for q,h in product(views,(-e,e)):
                        reads+=1
                        if decode(dot(M,q)+h,t)!=now[j]: return False,count,reads
                    for v in (-1,0,1):
                        if v and not now[j] and sum(x!=0 for x in now)>=s: continue
                        for h in (-e,e):
                            seen=decode(dot(M,views[0])+h,t)
                            if seen!=now[j]: return False,count,reads
                            state=add(M,v-seen,a)
                            for k,ww in enumerate(B):
                                for w,hh in product(ww,(-e,e)):
                                    reads+=1
                                    if decode(dot(state,w)+hh,t)!=(v if j==k else now[k]):
                                        return False,count,reads
    return True,count,reads
def criterion(A,B,s,t,e):
    for i,views in enumerate(B):
        for q in views:
            v=sorted([abs(dot(q,x)) for j,x in enumerate(A) if j!=i],reverse=True)
            if sum(v[:s])+e>=t or dot(q,A[i])-sum(v[:s-1])-e<=t:
                return False
    return True
def exhaustive():
    rng=random.Random(48)
    n=4
    count=reads=passed=0
    for case in range(15):
        A=[tuple(4*(i==j)+rng.choice([-1,0,1])*(j==4) for j in range(5)) for i in range(n)]
        B=[[tuple(4*(i==j)+rng.choice([-1,0,1])*(j!=i) for j in range(5)) for _ in range(2)] for i in range(n)]
        if case==0: B=[[x,x] for x in A]
        assert all(dot(x,x)<=25 for x in A+sum(B,[]))
        for s in range(1,5):
            for t,e in [(9,1),(8,0),(6,2),(12,3)]:
                ok,c,r=actual(A,B,s,t,e)
                assert ok==criterion(A,B,s,t,e)
                count+=c; reads+=r; passed+=ok
    assert 0<passed<240
    print('240 configurations, accepted',passed,'orders visited',count,'reads',reads)
def harmonics():
    m=4; xs=list(product([-1,1],repeat=m))
    rng=random.Random(74)
    A,B=[[[rng.choice([-1,0,1]) for _ in range(4)] for _ in xs] for _ in range(2)]
    weights=[F(0)]*(m+1)
    for k in range(m+1):
        for S in combinations(range(m),k):
            a,b=[[sum(v[j]*prod(x[i] for i in S) for x,v in zip(xs,M)) for j in range(4)] for M in [A,B]]
            weights[k]+=F(dot(a,b),4*len(xs)**2)
    assert sum(map(abs,weights))<=1
    for r in [F(-1),F(-2,5),F(0),F(2,5),F(4,5),F(1)]:
        p=q=F(0)
        for x,a in zip(xs,A):
            for y,b in zip(xs,B):
                ell=prod(1+r*i*j for i,j in zip(x,y))
                p+=ell*dot(a,b)/4
                q+=ell**3
        assert p/len(xs)**2==sum(c*r**j for j,c in enumerate(weights))
        assert q/len(xs)**2==(1+3*r*r)**m
    print('signed spectrum',*[str(w) for w in weights])
def long_run():
    # Score noise can repeat forever. A nonzero state error instead can accumulate.
    A=[(4,0,1),(0,4,-1)]; B=[(4,0,-1),(0,4,1)]
    M=(0,0,0); y=[0,0]
    for t in range(50000):
        j=t%2; v=[-1,0,1][(t//2+j)%3]
        old=decode(dot(M,A[j])+(-1)**t*2,8)
        assert old==y[j]
        M=add(M,v-old,A[j]); y[j]=v
        assert all(decode(dot(M,q)+e,8)==y[i] for i in (0,1) for q in (A[i],B[i]) for e in [-2,2])
    print('50000 stable writes, no error, final state',M)
    M=(0,0,0)
    for t in range(1,100):
        if decode(dot(M,A[0]),8)!=0: break
        M=add(M,1,A[0])
        assert decode(dot(M,B[0]),8)==1
        M=add(M,-1,B[0])
    assert t==5
    print('alternate insert/delete, first non-strict blank after',t-1,'cycles, score',dot(M,A[0]),'/25')

if __name__=='__main__':
    exhaustive(); harmonics(); long_run()
