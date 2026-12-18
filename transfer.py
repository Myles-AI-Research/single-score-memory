"""New, frozen follow-up. Change attribute order invariance only. Run in a separate process."""
import inventory as t
import sys,csv,json,hashlib
from pathlib import Path
from itertools import product
names='Petra Malik Rafi Yara'
bank=['pouch','carton','crate','tin']
t.frames[2]=(['now store @ in # please','please log @ at # now','move @ to # please'],
             ['please cancel @ now','withdraw @ from the log please'],
             ['please do not put @ in #','maybe move @ to # please'],
             ['locate @ for me','please check @ now','find @ now'])
original=t.learned
def unordered(ws):
    r=original(ws)
    return [r[0]]+sorted(r[1:])
def samples():
    for task in ['separate','directed']:
        if task=='separate':
            pool=list(product(names.split(),'copper zinc iron brass'.split(),'tack nail bolt'.split()))
        else:
            pool=[(n,outer,inner) for n,outer,inner in product(names.split(),bank,bank) if outer!=inner]
        t.catalog=lambda part:pool
        for s in range(3100,3116):
            h,qs=t.episode(2,s,3)
            yield task,s,h,qs
def main(out,lock):
    if lock:
        print(hashlib.sha256(json.dumps(list(samples())).encode()).hexdigest())
        return
    settings=json.loads((Path(__file__).parent/'results/locked.json').read_text())
    t.GATE=t.np.array(settings['gate'])
    with open(out,'w',newline='') as f:
        log=csv.writer(f,lineterminator='\n')
        log.writerow(['task','seed','encoder','memory','correct','answer','truth'])
        for task,s,h,qs in samples():
            target=[q[1] for q in qs]
            assert all((y==0)==(g in ['deleted','never']) for _,y,g in qs)
            for enc in ['learned','unordered','canonical']:
                t.learned=unordered if enc=='unordered' else original
                style='canonical' if enc=='canonical' else 'learned'
                d=t.parse(h,[q[0] for q in qs],style)
                for a in t.MODELS:
                    cfg=settings['grid'][f'3/{style}/{a}/0.0']
                    p=t.grid(a)[cfg.index(max(cfg))]
                    v=t.replay(*d,a,p,0.,s)
                    code=lambda x:''.join('-0+'[z+1] for z in x)
                    log.writerow([task,s,enc,a,t.score(v,target),code(v),code(target)])
if __name__=='__main__': main(sys.argv[1],sys.argv[1]=='lock')
