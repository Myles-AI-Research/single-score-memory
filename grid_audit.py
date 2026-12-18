"""Post hoc comparison. No training or selection. Replay the archived model on every cut."""
import csv, itertools, json, random, sys
from pathlib import Path
import inventory as inv
import numpy as np

ROOT=Path(__file__).resolve().parent/'results'
def code(xs):
    return ''.join('-0+'[v+1] for v in xs)

def by_gram(data,probes,arm,cut,seed):
    # Independent exact arithmetic for zero-noise reordered questions.
    keys=[x for x,_ in data]+[x for branch in probes for x in branch]
    z=np.stack(keys).astype(np.float64)
    prod=z[:,inv.LINKS[:,0]]*z[:,inv.LINKS[:,1]]
    if arm=='pair':
        gram=(prod@prod[:len(data)].T).astype(np.int64)
        scale=1024
    else:
        base=prod[:,:1023]
        gram=(base@base[:len(data)].T).astype(np.int64)*10000
        scale=10230000+295936
        if arm=='offset': gram-=295936
    levels=[round(t*100)*scale for t in cut]
    state=np.zeros(len(gram),dtype=np.int64)
    def label(i,j):
        q=100*int(state[i])
        return int(q>levels[j])-int(q< -levels[j])
    for i,(_,v) in enumerate(data):
        state+=(v-label(i,0))*gram[:,i]
    i=len(data); out=[]
    for xs in probes:
        y=label(i,1)
        if len(xs)==3 and y: y=label(i+(1 if y>0 else 2),1)
        out.append(y)
        i+=len(xs)
    return code(out)

def counts(a,b,y):
    return [sum(x==z for x,z in zip(a,y)),sum(x==z for x,z in zip(b,y)),
            sum(x!=z==w for x,w,z in zip(a,b,y)),sum(x==z!=w for x,w,z in zip(a,b,y))]
def main(out):
    locked=json.loads((ROOT/'locked.json').read_text())['grid']
    ref={(int(r['mode']),r['encoder'],r['memory'],float(r['eta']),int(r['seed'])):r['answers']
         for r in csv.DictReader((ROOT/'answers.csv').open())}
    cuts=inv.grid('pair')
    assert cuts==inv.grid('offset')
    rec=[]
    with (out/'grid_answers.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow('mode encoder eta wt rt seed pair neutral offset truth'.split())
        for m,enc in itertools.product(range(4),inv.ENCS):
            bank=[inv.inputs(2,s,m,enc) for s in range(1101,1117)]
            for eta,(wt,rt) in itertools.product([0.,.05],cuts):
                sums=[0]*10
                for seed,((data,probes),ys) in enumerate(bank,1101):
                    y=code(ys)
                    arm_out=[]
                    for arm in ['pair','neutral','offset']:
                        v=code(inv.replay(data,probes,arm,(wt,rt),eta,seed))
                        if m==3 and enc in ('canonical','learned') and not eta:
                            assert v==by_gram(data,probes,arm,(wt,rt),seed),(enc,arm,wt,rt,seed)
                        if arm!='neutral':
                            g=locked[f'{m}/{enc}/{arm}/{eta}']
                            if cuts[g.index(max(g))]==(wt,rt):
                                assert ref[m,enc,arm,eta,seed]==v
                        arm_out.append(v)
                    a,b,c=arm_out
                    writer.writerow([m,enc,eta,wt,rt,seed,a,b,c,y])
                    ab=counts(a,b,y); ac=counts(a,c,y); bc=counts(b,c,y)
                    sums=[x+y for x,y in zip(sums,ab+ac[1:]+bc[2:]+[len(ys)])]
                rec.append([m,enc,eta,wt,rt,*sums])
    with (out/'grid.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('mode encoder eta wt rt pair neutral fix_PN hurt_PN offset fix_PO hurt_PO fix_NO hurt_NO total'.split())
        w.writerows(rec)
    print('Replayed',len(rec),'cells. Frozen pair and offset predictions agree. Integer Gram cross-check passed.')
if __name__=='__main__':
    # In this process only. Neutral drops the final product and retains exactly the
    # offset arm's first 1023 normalized values, with zero last-coordinate contribution.
    orig=inv.feature
    def trial(x,name):
        if name!='neutral': return orig(x,name)
        v=orig(x,'offset')
        v[-1]=0.
        return v
    inv.feature=trial
    main(Path(sys.argv[1]))
