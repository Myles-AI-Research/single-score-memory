"""Independent exact verifier for the two stated finite witnesses. Standard library only."""
from pathlib import Path
import sys, csv
from math import isqrt, comb
d=98304
m=139023
n=d*d
Q=m**2
A=1598183

def prefixes(indices,a,b):
    # Integer weights for flips with probability a/(a+b).
    out={}; t=0; w=b**m
    for k in range(max(indices)+1):
        t+=w
        if k in indices: out[k]=t
        w=w*((m-k)*a)//((k+1)*b)
    return out

def verify(out):
    assert 1+comb(m,2)==9663627754<=n
    rows={r['kernel']:r for r in csv.DictReader((out/'finite.csv').open()) if int(r['d'])==d}
    shifted=rows['shift']; plain=rows['plain']
    ranks=[int(z) for z in (out/'bounds.txt').read_text().splitlines()]
    assert len(ranks)==159 and min(ranks)>A
    # Matched X,Y. For shift it suffices to upper-bound all flips beyond kD,
    # including a second tail that would actually be harmless.
    D=12012973138
    U=12072515625
    kD=(m-isqrt(D+A))//2
    kU=(m-isqrt(U))//2
    assert (m-2*kD)**2==D+A and (m-2*kU)**2==U
    own=prefixes({kD,kU-1,kU+1200},1,9)
    den=10**m
    assert 200*n*(den-own[kD])<=den
    assert (m-2*(kU+1200))>=0
    assert (n//2)*(own[kU+1200]-own[kU-1])>=6*den
    # Unrelated fair signs. All tested cuts exceed A, so only extreme overlaps contribute.
    ends=[(m-isqrt(t+A))//2-1 for t in ranks]
    assert all(k>=0 and (m-2*k)**2>t+A>=(m-2*k-2)**2 for k,t in zip(ends,ranks))
    q=4173849
    end=(m-isqrt(q))//2
    assert (m-2*end)**2==q
    acc=prefixes(set(ends+[end]),1,1)
    den=2**m
    # Round probabilities UP to rationals with denominator 10^50 before powering.
    base=10**50
    for j,k in enumerate(ends,1):
        p=(2*acc[k]*base+den-1)//den
        assert 400*n*j*(j+1)*comb(n-1,j)*p**j<=base**j
    mu=(n-n//2)*2*acc[end]
    assert mu>150*den and (mu-150*den)**2>=12*mu*den
    assert 25*U<=14*Q+50*150*q
    # Fixed threshold 0.3108. Both strict inequalities, including interference.
    assert sum(ranks)==594099574 and sum(ranks[:-1])==590888508
    assert 10000*sum(ranks)<308*(Q+A)
    assert 10000*(D-sum(ranks[:-1]))>5908*(Q+A)
    assert int(plain['fail'])==151 and int(shifted['safe'])==159
    assert int(plain['q_fail'])==q and int(plain['diag_ub'])==U
    assert int(shifted['diag_lb'])==D and int(shifted['A'])==A
    print('Exact binomial checks passed for both witnesses, 159 ranks, threshold 0.3108.')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Do not disable assertions')
    verify(Path(sys.argv[1]))
