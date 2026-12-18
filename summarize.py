"""One row per condition, preserving paired comparisons and worst cases."""
import inventory as inv
from pathlib import Path
import csv,sys,json,statistics as st
from collections import defaultdict,Counter
from itertools import product
def summarize(out):
    db={}
    meta=json.loads((out/'locked.json').read_text())
    qs={(m,s):inv.episode(2,s,m)[1] for m,s in product(range(4),range(1101,1117))}
    with (out/'answers.csv').open() as f:
        for r in csv.DictReader(f):
            k=(int(r['mode']),r['encoder'],r['memory'],r['eta'],int(r['seed']))
            assert k not in db
            p=['-0+'.index(c)-1 for c in r['answers']]
            assert len(p)==54 and sum(x==v for x,(_,v,_) in zip(p,qs[k[0],k[-1]]))==int(r['correct'])
            db[k]=p
    assert len(db)==4*4*11*2*16
    with (out/'summary.csv').open('w',newline='') as f,(out/'failures.csv').open('w',newline='') as g:
        log=csv.writer(f,lineterminator='\n')
        err=csv.writer(g,lineterminator='\n')
        log.writerow('mode encoder memory eta wt rt hits kept changed deleted never chain fix hurt stale worst worst_hits sd_hits leave_one_out_min_delta leave_one_out_max_delta'.split())
        err.writerow('mode encoder memory eta seed q input target answer'.split())
        for m,e,a,eta in product(range(4),inv.ENCS,inv.MODELS,('0.0','0.05')):
            c=Counter(); totals=[]; delta=[]; failures=[]
            for s in range(1101,1117):
                p=db[m,e,a,eta,s]
                ref=db[m,e,'outer',eta,s]
                n=d=0
                for j,((q,y,grp),x,b) in enumerate(zip(qs[m,s],p,ref)):
                    c[grp]+=x==y
                    c['fix']+=x==y!=b
                    c['hurt']+=x!=y==b
                    c['stale']+=grp=='changed' and x==-y
                    n+=x==y
                    d+=(x==y)-(b==y)
                    if x!=y: failures.append([m,e,a,eta,s,j,q,y,x])
                totals.append(n);delta.append(d)
            perf=meta['grid'][f'{m}/{e}/{a}/{eta}']
            pair=inv.grid(a)[perf.index(max(perf))]
            worst=1101+totals.index(min(totals))
            log.writerow([m,e,a,eta,*pair,sum(totals),*[c[k] for k in
                         'kept changed deleted never chain fix hurt stale'.split()],worst,
                         min(totals),round(st.stdev(totals),3),sum(delta)-max(delta),sum(delta)-min(delta)])
            err.writerows([r for r in failures if r[4]==worst][:3])
if __name__=='__main__': summarize(Path(sys.argv[1]))
