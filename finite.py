"""Integer bounds for preselected, equal-width exact quadratic kernels. No catalogue sampled."""
from pathlib import Path
from math import isqrt,log,log1p,comb
from bisect import bisect_right,bisect_left
from collections import defaultdict
import csv,sys
W=10**80

def distribution(m,odds):
    # B(m,1/(1+odds)), unnormalized. Bound every retained weight
    # by two integers. Outside the retained band each term is at most one.
    mid=(m+1)//(odds+1)
    table={mid:(W,W)}
    for step in [-1,1]:
        k=mid; l=h=W
        while 0<=k+step<=m:
            num,den=((m-k,(k+1)*odds) if step==1 else (k*odds,m-k+1))
            l=l*num//den
            h=(h*num+den-1)//den
            k+=step
            table[k]=(l,h)
            if h==1: break
    return table

class Law:
    def __init__(self,m,tab,score):
        bins=defaultdict(lambda:[0,0])
        for k,(l,h) in tab.items():
            pair=bins[score(k)]
            pair[0]+=l;pair[1]+=h
        self.val=sorted(bins)
        self.low=[0]; self.high=[m+1-len(tab)]
        for x in self.val:
            self.low.append(self.low[-1]+bins[x][0])
            self.high.append(self.high[-1]+bins[x][1])
        self.L=self.low[-1]; self.H=self.high[-1]
        self.omit=m+1-len(tab)
        assert self.L<=self.H and (self.H-self.L)*10**60<self.L
    def fail(self,cut):
        i=bisect_right(self.val,cut)
        return self.low[i]/self.H,min(1.,self.high[i]/self.L)
    def floor(self,den):
        # P(Z < x) <= 1/den, including any omitted mass.
        i=bisect_right(self.high,self.L//den)-1
        assert 0<=i<len(self.val)
        return self.val[i]
    def ceil(self,num,den):
        # P(Z <= x) >= num/den
        target=(num*self.H+den-1)//den
        return self.val[bisect_left(self.low,target)-1]
    def upper_rank(self,j,n):
        # A union over j-subsets of a row. Bound P(Z>x) <= j/[3(n-1) B]
        # where B^j >= 400 n j(j+1). Linear interpolation bounds a fractional power of 2.
        L=(400*n*j*(j+1)).bit_length()
        k,r=divmod(L,j)
        p,q=j*j,3*(n-1)*(j+r)*(1<<k)
        target=self.H-self.L*p//q+self.omit
        i=bisect_left(self.high,target)
        assert 1<=i<len(self.high)
        return self.val[i-1]
    def lower_rank(self,j,C):
        # Lower bound P(Z >= x), compare the binomial mean to the requested rank.
        need=j+12+isqrt(12*j+144)+1
        if need>C: return 0
        i=bisect_right(self.low,self.L-(need*self.H+C-1)//C)-1
        assert 0<=i<len(self.val)
        return self.val[i]

def calc(d,m,offset,kind):
    n=d*d
    a=offset; Q=m*m+a
    own=Law(m,distribution(m,9),lambda k:(m-2*k)**2-a)
    other=Law(m,distribution(m,1),lambda k:abs((m-2*k)**2-a))
    low,high=own.fail(14*Q//25)
    assert high-low < 1e-14
    i=bisect_right(own.val,14*Q//25)
    lo_weight,hi_weight=own.low[i],own.high[i]
    lp_min=n*log1p(-high)/log(10)
    lp_max=n*log1p(-low)/log(10)
    R=n//2; C=n-R
    D=own.floor(200*n)
    U=own.ceil(6,R)
    # Best sufficient load under the simultaneous upper envelope.
    cum=[0]
    for j in range(1,min(n,100000)+1):
        cum.append(cum[-1]+other.upper_rank(j,n))
        if 25*(D-cum[-1]-cum[-2])<=14*Q: break
    else: raise ValueError('extend scan')
    safe=j-1
    # First load excluded using the weakest diagonal in the first half
    # and the j-th largest absolute off-target entry in the other half.
    fail=1 if 25*U<=14*Q else None
    q=0
    for j in range(1,min(C,100000)):
        if fail: break
        q=other.lower_rank(j,C)
        if 25*(U-2*j*q)<=14*Q:
            fail=j+1
            break
    assert fail and safe<fail
    # Store the actual strict threshold interval as fractions with common denominator 25Q.
    lo=7*Q+25*cum[safe] if safe else None
    hi=25*(D-cum[safe-1])-7*Q if safe else None
    if safe: assert lo<hi
    sample=[1,2,4,8,16,32,64,128,151,159,202,223,256,512,1024,2048,4096,safe,fail]
    for j in range(len(cum),min(max(sample),C)+1):
        cum.append(cum[-1]+other.upper_rank(j,n))
    rows=[]
    for s in sorted(set(sample)-{0}):
        if s>min(C,n-1): continue
        w=other.lower_rank(s,C)
        rows.append([d,m,kind,s,Q,cum[s],cum[s-1],s*w,D,U,
                     int(25*(D-cum[s]-cum[s-1])>14*Q),int(s>=fail)])
    return [d,n,m,1+m*(m-1)//2,kind,a,Q,lo_weight,own.H,hi_weight,own.L,
            format(lp_min,'.10g'),format(lp_max,'.10g'),D,U,safe,lo,hi,25*Q,fail,q],rows,[cum[j]-cum[j-1] for j in range(1,safe+1)]

def selftest():
    # Independent integer binomial sums for small cubes.
    for m in (7,8,31,64,129,510):
        for odds in (1,9):
            tab=distribution(m,odds)
            for a in [0,3*m]:
                score=lambda k:abs((m-2*k)**2-a)
                z=Law(m,tab,score)
                numer=defaultdict(int)
                for k in range(m+1): numer[score(k)]+=comb(m,k)*odds**(m-k)
                total=(1+odds)**m
                for i,x in enumerate(z.val,1):
                    got=sum(w for u,w in numer.items() if u<=x)
                    assert z.low[i]*total<=got*z.H and z.high[i]*total>=got*z.L
                n=2048
                assert sum(w for u,w in numer.items() if u<z.floor(n))*n<=total
                assert sum(w for u,w in numer.items() if u<=z.ceil(6,n))*n>=6*total
                for j in (1,2,5,20,100):
                    q=z.upper_rank(j,n)
                    p=sum(w for u,w in numer.items() if u>q)
                    assert comb(n-1,j)*p**j*(400*n*j*(j+1))<=total**j
                    q=z.lower_rank(j,n//2)
                    v=sum(w for u,w in numer.items() if u>=q)*(n//2)
                    assert v>=j*total and (v-j*total)**2>=12*v*total
    print('Exact small binomial checks passed.')

def main(out):
    selftest()
    with (out/'finite.csv').open('w',newline='') as f,(out/'loads.csv').open('w',newline='') as g:
        logrow=csv.writer(f,lineterminator='\n');logload=csv.writer(g,lineterminator='\n')
        logrow.writerow('d n m dimension kernel A Q bad_lo_num bad_lo_den bad_hi_num bad_hi_den log10_pass_lo log10_pass_hi diag_lb diag_ub safe theta_lo theta_hi theta_den fail q_fail'.split())
        logload.writerow('d m kernel s Q upper_s upper_previous selected_lower_s diag_lb diag_ub certified excluded'.split())
        for d in [32,64,128,256,512,1024,2048,3072,4096,4608,5120,5632,6144,8192,12288,16384,
                  32768,65536,98304,114688,131072,262144,524288,1048576]:
            m=(1+isqrt(8*d*d-7))//2
            assert m<=2*d and 1+m*(m-1)//2<=d*d<1+m*(m+1)//2
            for kind,a in [('plain',0),('shift',int(m*log(d)))]:
                rec,rows,bounds=calc(d,m,a,kind)
                logrow.writerow(rec);logload.writerows(rows)
                if d==98304 and kind=='shift':
                    assert len(bounds)==159 and min(bounds)>=a
                    (out/'bounds.txt').write_bytes((''.join(str(v)+'\n' for v in bounds)).encode())
                print(d,kind,rec[11],rec[15],rec[19])
if __name__=='__main__': main(Path(sys.argv[1]))
