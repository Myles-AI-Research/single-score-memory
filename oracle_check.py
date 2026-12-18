"""Reconstruct ground truth by reading text. This code never supplies predictions."""
import re,sys
from inventory import episode,canonical,words,phrase,catalog
def identity(x):
    names=re.findall('[A-Z][a-z]+',x)
    assert len(names)==1
    attrs=re.findall(r'\b(?:maple|cedar|pine|oak|felt|cotton|silk|flax|linen|satin|wool|denim)\b',x)
    items=re.findall(r'\b(?:pin|rod|plank|cord|strip|ribbon|patch|sash|scarf)\b',x)
    assert len(attrs)==len(items)==1
    return names[0],attrs[0],items[0]
def reconstruct(h,qs):
    db={}; first={}; count=0
    for x in re.findall(r'[^.]+',h):
        key=identity(x)
        if any(w in x for w in ('do not','maybe','rumor')): continue
        count+=1
        z=int('east' in x)-int('west' in x)
        if not z:
            assert key in db
            del db[key]
        else:
            db[key]=z
            first.setdefault(key,z)
    assert count==166 and len(db)==30 and len(first)==36
    for q,target,g in qs:
        lhs,sep,rhs=q.partition(' if east then ')
        key=identity(lhs)
        y=db.get(key,0)
        if sep:
            a,b=rhs.split(' otherwise ')
            v,w=(db[identity(z)] for z in (a,b))
            assert g=='chain' and y and v==-w
            y=v if y==1 else w
        else:
            category=('never' if key not in first else 'deleted' if key not in db
                      else 'kept' if first[key]==y else 'changed')
            assert g==category
        assert target==y
if __name__=='__main__':
    n=0
    for part,seeds in enumerate([range(9),range(101,105),range(1101,1117)]):
        for s in seeds:
            for m in range(4):
                reconstruct(*episode(part,s,m))
                n+=54
    assert all(canonical(words(phrase(k,i)))==list(k) for k in catalog(1) for i in range(4))
    print('Verified all',n,'generated reference answers by replay of raw text.')

