"""Post-lock diagnostic. Stable edits, finite random catalogues and analytic worst cases."""
import os
for k in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS']:
    os.environ[k]='1'
import numpy as np
from pathlib import Path
import sys,csv,itertools,math

def stats(G,n,eta):
    # Each catalogue has two query rows per candidate.
    idx=np.arange(2*n); col=idx%n
    own=G[idx,col].copy()
    off=abs(G); off[idx,col]=0
    acc=np.cumsum(np.sort(off)[:,::-1],axis=1)
    lo=acc.max(axis=0)+eta
    hi=(own[:,None]-np.column_stack([np.zeros(2*n),acc[:,:-1]])).min(axis=0)-eta
    s=int(np.count_nonzero(lo<hi))
    if s<n: assert lo[s]>=hi[s]
    return s,float(own.min()),float(lo[min(s,n-1)]),float(hi[min(s,n-1)])
def typical(G,n,rng):
    ok=0; worst=10**6; blanks=0
    # A different metric. Independent labels and fixed test threshold.
    for _ in range(32):
        v=np.zeros(n)
        v[rng.choice(n,32,replace=False)]=rng.choice([-1,1],32)
        true=np.tile(v,2)
        score=G@v
        hit=(np.where(abs(score)>.25,np.sign(score),0)==true)
        ok+=hit.sum(); worst=min(worst,hit.sum())
        blanks+=((true==0)&(~hit)).sum()
    return int(ok),int(worst),int(blanks)
def grams(d,n,seed):
    rng=np.random.default_rng(seed)
    m=2*d
    X=rng.choice([-1.,1.],(n,m))
    Y=X*np.where(rng.random((n,m))<.1,-1,1)
    Z=np.vstack((X,Y))
    v=Z@X.T/m
    yield 'prefix32',Z[:,:32]@X[:,:32].T/32
    yield 'full',v
    yield 'outer',(Z[:,:d]@X[:,:d].T/d)*(Z[:,d:]@X[:,d:].T/d)
    for degree in [2,3]:
        mask=rng.integers(0,m,(degree,d*d-1))
        W=Z[:,mask[0]]
        for i in range(1,degree): W*=Z[:,mask[i]]
        F=W@W[:n].T/(d*d-1)
        if degree==2:
            yield 'pair',F
            # Formula for the sharp quadratic offset evaluated at finite n,d.
            a=math.log(n/d)/(2*d)
            yield 'offset',(F-a)/(1+a)
        else: yield 'triple',F
def main(path):
    with open(path,'w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('d n seed feature eta capacity_or_match min_own lo hi correct worst false_positives'.split())
        for d,n in [(32,1024),(64,192),(128,192)]:
            for seed in range(45,49):
                for name,G in grams(d,n,seed):
                    slot=name in ['prefix32','full']
                    av=() if slot else typical(G,n,np.random.default_rng(seed+100))
                    for eta in [0.,.05,.28]:
                        if slot:
                            v=G.copy()
                            own=v[np.arange(2*n),np.arange(2*n)%n].copy()
                            v[np.arange(2*n),np.arange(2*n)%n]=-1
                            lo=v.max()+eta;hi=own.min()-eta
                            r=[int(lo<hi),own.min(),lo,hi]
                        else: r=stats(G,n,eta)
                        w.writerow([d,n,seed,name,eta,r[0],*[round(v,8) for v in r[1:]],*(av or ('','',''))])
if __name__=='__main__': main(sys.argv[1])
