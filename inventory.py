"""Controlled inventory language. No split, role, operation or target is input to a memory."""
import os
for key in ('MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import random, hashlib, re, json, sys, time, csv, itertools, math
from pathlib import Path
from collections import defaultdict,Counter

from statistics import mean

def words(x):
    return re.findall("[A-Za-z]+(?:'s)?",x)
pools=[
    ("Ada Joel Ira Kim Uma Jo Ezra Leo Theo May Cal Nina",
     "felt cotton silk flax", "cord strip ribbon"),
    ("Faye Neal Linn Arun Niko Jan Mabel Rina Ivan Eli Vic Erin",
     "maple cedar pine oak", "pin rod plank"),
    ("Zoya Remi Omar Elise Nora Saul Leon Dara Fiona Felix Yuki Hana",
     "linen satin wool denim", "patch sash scarf")]
# The test frames are separate strings. Frame choices are independent of item identity.
frames=[
 (["place @ in #","log @ at #","move @ to #","correction store @ in #","now put @ at #"],
  ["remove @ from the log","cancel @","forget @","withdraw @"],
  ["maybe move @ to #","do not log @ at #","ignore the rumor about @ in #"],
  ["where is @","find @","check @","locate @"]),
 (["please put @ in #","now log @ in #","move @ into #","correction place @ at #"],
  ["please remove @","withdraw @ from the log"],
  ["maybe put @ in #","do not move @ to #"],
  ["please find @","now check @"]),
 (["store @ at # now","please move @ to # now","correction please log @ in #",
   "place @ in # please","put @ in # for now"],
  ["now cancel @","forget @ please","withdraw @ now","remove @ please"],
  ["ignore the rumor about @ at #","do not place @ in #","maybe store @ in #"],
  ["please locate @","where is @ now","check @ please","find @ for me"])]
def phrase(triple,style):
    a,b,c=triple
    if style==3: return f"the {c} in {b} from {a}"
    return (f"{a}'s {b} {c}", f"the {b} {c} of {a}",f"the {b} {c} for {a}")[style]
def catalog(part):
    return list(itertools.product(*(w.split() for w in pools[part])))
def episode(part,seed,mode):
    rng=random.Random(60101+seed)
    keys=rng.sample(catalog(part),42)
    # Three groups of 10 live, 6 retired, 6 never entered.
    old=[rng.choice([-1,1]) for _ in keys]
    new=old[:36]+[0]*6
    hist=[]
    def emit(k,act,sty):
        form=rng.choice(frames[part][act])
        hist.append(form.replace('@',phrase(keys[k],sty)).replace('#',rng.choice(['east','west'])
             if act==2 else ('east' if new[k]==1 else 'west')))
    for k in range(36):
        emit(k,0,0)
    for r in range(5):
        order=list(range(10,36))
        rng.shuffle(order)
        for k in order:
            if r==4 and k>=30:
                new[k]=0
            elif k<20 or k>=30 or r%2==0:
                new[k]*=-1
            elif r==3:
                new[k]=old[k]
            emit(k,int(new[k]==0),((1 if mode==2 else 3)*((r+1)%2)) if mode>=2 else 0)
        for _ in range(5):
            emit(rng.randrange(len(keys)),2,rng.randrange(3))
    assert all(new[i]==-old[i] for i in range(10,20))
    qs=[]
    def ask(k):
        return rng.choice(frames[part][3]).replace('@',phrase(keys[k],(3 if mode==3 else 2) if mode else 0))
    for k in range(42):
        qs.append((ask(k),new[k],'kept' if k<10 else 'changed' if k<30 else 'deleted' if k<36 else 'never'))
    for k in rng.sample(range(30),12):
        j,l=rng.sample([z for z in range(30) if z!=k],2)
        if new[j]==new[l]:
            l=rng.choice([z for z in range(30) if z!=k and new[z]!=new[j]])
        qs.append((ask(k)+' if east then '+ask(j)+' otherwise '+ask(l),new[j if new[k]>0 else l],'chain'))
    assert all((v==0)==(group in ('never','deleted')) for _,v,group in qs)
    return '. '.join(hist)+'.',qs

# Closed vocabulary of ordinary grammar words, inferred only from training utterances.
def training():
    rng=random.Random(919)
    for _ in range(48):
        for idx,bank in enumerate(frames[0]):
            for form in bank:
                key=rng.choice(catalog(0))
                side=rng.choice(['east','west'])
                value=(1 if side=='east' else -1) if idx==0 else 0 if idx==1 else 2 if idx==2 else 3
                p=phrase(key,rng.randrange(3))
                yield form.replace('@',p).replace('#',side),key,value
grammar={w for bank in frames[0] for form in bank for w in words(form)}
grammar.update(['the','of','for','east','west'])
gindex={w:i for i,w in enumerate(sorted(grammar))}
def token(w):
    if w in grammar: return gindex[w]
    return len(grammar)+(2 if w.endswith("'s") else int(w.istitle()))
V=len(grammar)+4
def context(ws):
    ids=[token(w) for w in ws]
    x=np.zeros((len(ids),3*V+1))
    pad=[V-1]+ids+[V-1]
    for i in range(len(ids)):
        for j in range(3): x[i,j*V+pad[i+j]]=1
    x[:,-1]=1
    return x
def bow(ws):
    return np.bincount([token(w) for w in ws]+[V-1],minlength=V).astype(float)
def fit(data):
    x,y=map(np.asarray,zip(*data))
    return np.linalg.solve(x.T@x+.2*np.eye(x.shape[1]),x.T@y).astype('f')
def train():
    actions=[]; roles=[]
    for q,key,v in training():
        ws=words(q)
        actions.append((bow(ws),np.eye(5)[v+1]))
        for w,f in zip(ws,context(ws)):
            z=w.removesuffix("'s")
            roles.append((f,np.eye(4)[1+key.index(z) if z in key else 0]))
    return fit(actions),fit(roles)
ACT,ROLE=train()
def action(q):
    return (bow(words(q))@ACT).argmax().item()-1
def canonical(ws):
    owner=next((w for w in ws if w.removesuffix("'s").istitle()),'')
    k=ws.index(owner) if owner else -5
    z=ws[k+1:k+3] if owner.endswith("'s") else ws[max(k-3,0):max(k-1,0)]
    if k>=4 and ws[k-1]=='from' and ws[k-3]=='in':
        z=[ws[k-2],ws[k-4]]
    return [owner.removesuffix("'s")]+z
def learned(ws):
    prob=context(ws)@ROLE
    return [ws[int(prob[:,j].argmax())].removesuffix("'s") for j in (1,2,3)]
def hashvec(text,bits):
    data=hashlib.shake_256(text if isinstance(text,bytes) else text.encode()).digest(bits//8)
    return np.unpackbits(np.frombuffer(data,'u1')).astype('f')*2-1
def raw(ws):
    return sum(hashvec(w,64) for w in ws)
def bucket(ws):
    return (action(' '.join(ws)), next((v for v in ('of','for') if v in ws and ws.index(v)+1<len(ws)
      and ws[ws.index(v)+1].istitle()),'own'))
def center():
    db=defaultdict(list)
    for t,_,_ in training(): db[bucket(words(t))].append(raw(words(t)))
    return {k:np.mean(v,axis=0) for k,v in db.items()}
CENTER=center()
def encode(q,enc):
    ws=words(q)
    if enc in ('raw','center'):
        x=raw(ws)
        if enc=='center': x=x-CENTER.get(bucket(ws),0)
        return np.where(x>=0,1.,-1.).astype('f')
    return hashvec(' '.join((learned if enc=='learned' else canonical)(ws)),64)
def parse(history,questions,enc):
    events=[]
    for q in history.split('.'):
        if not q.strip(): continue
        v=action(q)
        if abs(v)<=1: events.append((encode(q,enc),v))
    probes=[]
    for q in questions:
        fields=re.split(r' if east then | otherwise ',q)
        probes.append([encode(f,enc) for f in fields])
    return events,probes

def wiring():
    rng=random.Random(343)
    return np.array([rng.sample(range(64),3) for _ in range(1024)],'u1')
LINKS=wiring()
def feature(x,name):
    if name=='triple':
        return x[LINKS].prod(axis=1)/32
    if name=='dense':
        return hashvec(x.astype('<f4',copy=False).tobytes(),1024)/32
    p=np.outer(x[:32],x[32:]).reshape(-1)/32
    if name in ('pair','offset'):
        p=x[LINKS[:,0]]*x[LINKS[:,1]]/32
    if name=='offset':
        p[-1]=.17
        p/=np.linalg.norm(p)
    return p
def gate_input(z,v):
    return np.array([1.,abs(z),z*v,int(v==0),abs(z-v)])
def sig(z):
    return 1/(1+math.exp(-min(20.,max(-20.,z))))
def gate_train():
    # Exact reverse-mode derivatives away from clipping and abs kinks.
    # Only the five parameters of the scalar write gate are fitted.
    par=np.array([1.,0.,0.,0.,0.])
    for epoch in range(4):
        for seed in range(9):
            h,qs=episode(0,seed,seed%3)
            enc=('learned','raw','center')[seed%3]
            data,probes=parse(h,[q[0] for q in qs[:42]],enc)
            M=np.zeros(1024); trace=[]
            for x,v in data:
                p=feature(x,'outer').astype(float)
                z=M@p; f=gate_input(z,v); b=sig(par@f)
                df=np.array([0.,np.sign(z),v,0.,np.sign(z-v)])
                trace.append((p,f,(v-z)*b*(1-b),df@par,b))
                M+=(v-z)*b*p
            grad=np.zeros_like(M)
            for ps,q in zip(probes,qs):
                p=feature(ps[0],'outer')
                grad+=(M@p-q[1])*p/42
            dp=np.zeros_like(par)
            for p,f,k,g,b in reversed(trace):
                dot=grad@p
                dp+=dot*k*f
                grad+=dot*(k*g-b)*p
            par-=.8*dp
    return par

MODELS=('outer','triple','pair','offset','dense','delta','gate','slot','short','recent','exact')
ENCS=('raw','center','learned','canonical')
def grid(model):
    if model in ('delta','gate'): a=[.6,.85,1.]
    elif model in ('slot','short'): a=[.4,.6,.8]
    elif model=='recent': a=[.4,.6,.8]
    elif model=='exact': a=[.85,.92,.94]
    else: a=[.25,.45,.65]
    b=a if model in ('slot','short','recent','exact') else [.22,.43,.64]
    if model=='recent': return [(0.,b) for b in [.2,.3,.4,.5,.6,.7,.8,.9,.94]]
    return list(itertools.product(a,b))
def ternary(z,t):
    return int(z>t)-int(z < -t)
def pack(x):
    return int.from_bytes(np.packbits(x>0).tobytes(),'little')
def replay(data,probes,model,pair,eta,seed):
    rng=random.Random(6536+seed)
    wt,rt=pair
    # The same signed perturbation is applied to all scores at a given decision.
    # Draw for both hops even if a blank terminates the first hop.
    def err(): return rng.choice([-eta,eta])
    if model in ('slot','short','recent','exact'):
        width=32 if model=='short' else 64
        def key(x): return pack(x[:width])
        keys=np.zeros(454,'uint32' if width==32 else 'uint64')
        val=np.zeros(454,'int8')
        n=0
        def find(k,t,e):
            if not n: return -1
            if model=='exact':
                match=np.flatnonzero(keys[:n]==k)
                return int(match[0]) if len(match) and 1+e>t else -1
            dist=np.bitwise_count(keys[:n]^np.uint64(k))
            j=n-1-int(dist[::-1].argmin())
            return j if 1-int(dist[j])/(width/2)+e>t else -1
        for x,v in data:
            k=key(x); e=err(); j=-1 if model=='recent' else find(k,wt,e)
            if model!='recent' and not v:
                if j>=0:
                    n-=1
                    keys[j],val[j]=keys[n],val[n]
            else:
                if model=='recent' or j<0:
                    assert n<454
                    j=n; n+=1
                keys[j]=k; val[j]=v
        def ask(x,e):
            j=find(key(x),rt,e)
            return 0 if j<0 else int(val[j])
    else:
        M=np.zeros(1024,'f')
        for x,v in data:
            p=feature(x,model)
            z=float(M@p)+err()
            if model=='offset': z-=2*float(M[-1]*p[-1])
            if model=='gate': inc=wt*sig(GATE@gate_input(z,v))*(v-z)
            elif model=='delta': inc=wt*(v-z)
            else: inc=v-ternary(z,wt)
            M+=np.float32(inc)*p
        def ask(x,e):
            p=feature(x,model)
            if model=='offset': p[-1]*=-1
            return ternary(float(M@p)+e,rt)
    pred=[]
    for xs in probes:
        v=ask(xs[0],err()); e=err()
        if len(xs)==3 and v: v=ask(xs[1 if v==1 else 2],e)
        pred.append(v)
    return pred

def inputs(part,seed,mode,enc):
    h,qs=episode(part,seed,mode)
    qs0=[q[0] for q in qs]
    return parse(h,qs0,enc),[q[1] for q in qs]
def score(v,y):
    return sum(x==z for x,z in zip(v,y))
def tune():
    db={}
    for mode,enc in itertools.product(range(4),ENCS):
        samples=[inputs(1,i,mode,enc) for i in range(101,105)]
        for model,eta in itertools.product(MODELS,(0.,.05)):
            perf=[sum(score(replay(*d,model,p,eta,i),y) for i,(d,y) in enumerate(samples,101))
                  for p in grid(model)]
            db[f'{mode}/{enc}/{model}/{eta}']=perf
    return db
def evaluate(db,out):
    # Predictions are full ternary answers, in the order returned by episode.
    with (out/'answers.csv').open('w',newline='') as f:
        log=csv.writer(f,lineterminator='\n')
        log.writerow(['mode','encoder','memory','eta','seed','correct','answers'])
        for mode,seed,enc in itertools.product(range(4),range(1101,1117),ENCS):
            d,y=inputs(2,seed,mode,enc)
            for model,eta in itertools.product(MODELS,(0.,.05)):
                perf=db[f'{mode}/{enc}/{model}/{eta}']
                p=grid(model)[perf.index(max(perf))]
                v=replay(*d,model,p,eta,seed)
                log.writerow([mode,enc,model,eta,seed,score(v,y),''.join('-0+'[i+1] for i in v)])

def digest(part):
    h=hashlib.sha256()
    for s in [range(9),range(101,105),range(1101,1117)][part]:
        for m in range(4):
            h.update(json.dumps(episode(part,s,m),separators=(',',':')).encode())
    return h.hexdigest()
def main():
    global GATE
    mode=sys.argv[1]; out=Path(sys.argv[2])
    out.mkdir(exist_ok=True)
    if mode=='lock':
        GATE=gate_train()
        info=dict(materials=[digest(i) for i in range(3)],gate=list(GATE),grid=tune(),
                  parameters=[ACT.size,ROLE.size,64*len(CENTER),GATE.size])
        (out/'locked.json').write_text(json.dumps(info,indent=1)+'\n',encoding='utf8')
        print({k:v for k,v in info.items() if k!='grid'})
    elif mode=='test':
        info=json.loads((out/'locked.json').read_text())
        assert info['materials']==[digest(i) for i in range(3)]
        GATE=np.array(info['gate'])
        evaluate(info['grid'],out)
    else: raise ValueError(mode)
if __name__=='__main__': main()

