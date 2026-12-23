"""Fail closed on a missing reference input. Replay into a fresh directory."""
from pathlib import Path
import csv,hashlib,itertools,json,sys,re,subprocess,tempfile,shutil,os
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
if not __debug__: raise RuntimeError('Run without Python optimization flags')
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def integrity():
    manifest={}
    for line in Path('SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,name=line.split('  ',1)
        p=Path(name)
        assert p.is_file() and p.resolve().is_relative_to(ROOT),name
        assert name not in manifest and sha(p)==h,name
        manifest[name]=h
    required=set('.gitattributes LICENSE README.md Protocol.md Verification.md Methods.md Memory.lean Finite.lean finite.py certificate.py grid_audit.py check.py inventory.py oracle_check.py profile_run.py summarize.py transfer.py cube.py verify.py build.py check_pdf.py get_style.py STYLE-LICENSE BUILD.md paper.pdf paper.tex paper.typ requirements.txt requirements-build.txt'.split())
    required.update('results/'+v for v in 'check.txt lean.txt timing.csv combined.txt grid.csv grid_answers.csv bounds.txt loads.csv finite.csv answers.csv cube.csv locked.json summary.csv failures.csv transfer.csv'.split())
    assert set(manifest)==required,(required-set(manifest),set(manifest)-required)
    for path in ['README.md','BUILD.md','Protocol.md','Methods.md','Verification.md']:
        src=Path(path).read_text(encoding='utf8')
        for target in re.findall(r'\]\(([^)]+)\)',src):
            if not target.startswith('https://'): assert Path(target.split('#')[0]).exists(),target
    code=Path('Memory.lean').read_text(encoding='utf8')
    prints=re.findall('^#print axioms (\\w+)',code,re.M)
    assert len(prints)==len(set(prints))==20
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx)\b',code)
    assert Path('results/lean.txt').read_text().splitlines()==[
        "'Cue."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in prints]
    code+='\n'+Path('Finite.lean').read_text(encoding='utf8')
    prints=re.findall(r'^#print axioms (\w+)',code,re.M)
    assert len(prints)==len(set(prints))==24
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx)\b',code)
    assert Path('results/combined.txt').read_text().splitlines()==["'Cue."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in prints]
    print(len(required),'manifest entries and local links OK. Stored Lean reports checked for scope.')
def rows(name):
    with open('results/'+name,encoding='utf8') as f: return list(csv.DictReader(f))
def report():
    r=rows('summary.csv')
    db={(v['mode'],v['encoder'],v['memory'],v['eta']):v for v in r}
    assert len(db)==len(r)==352
    for v in r:
        assert int(v['hits'])==sum(int(v[j]) for j in ['kept','changed','deleted','never','chain'])
        assert int(v['hits'])-int(db[v['mode'],v['encoder'],'outer',v['eta']]['hits'])==int(v['fix'])-int(v['hurt'])
    def get(m,e,a,key='hits',eta='0.0'):
        return int(db[str(m),e,a,eta][key])
    paper=Path('paper.tex').read_text(encoding='utf8')
    legacy=Path('paper.typ').read_text(encoding='utf8')
    assert not re.search(r'(?i)anonymous|[\u3400-\u9fff]',paper)
    assert re.findall(r'\\author\s*\{([^}]*)\}',paper)==['']
    assert re.findall(r'pdfauthor\s*=\s*\{([^}]*)\}',paper)==['']
    assert r'\usepackage[preprint]{jmlr2e}' in paper
    assert re.findall(r'\\section\{([^}]+)\}',paper)==re.findall(r'^= \d+\. (.*)$',legacy,re.M)
    assert re.findall(r'\\label\{res:(\d+)\}',paper)==list('123456789')
    assert re.findall(r'\\label\{tab:(\d+)\}',paper)==list('1234')
    assert len(re.findall(r'\\bibitem\[',paper))==19
    assert all('https://arxiv.org/abs/'+v+'}' in paper for v in re.findall(r'#ref\("([^"]+)"\)',legacy))
    assert all(v+'}' in paper for v in re.findall(r'#link\("([^"]+)"\)',legacy))
    def table(name,nums):
        row=','.join('['+str(v)+']' for v in [name,*nums])
        assert row in legacy,row
        actual=' & '.join(map(str,[name,*nums]))+r' \\'
        assert actual in paper.splitlines(),actual
    for a,name in zip('outer pair offset triple dense delta gate slot short recent exact'.split(),
             ['Split outer product','Sampled pairs','Pairs with negative offset','Sampled triples',
              'Dense rehash','Delta','Learned gated Delta','64-bit merging slots','32-bit merging slots',
              'Latest nearest record','Exact equality']):
        table(name,[get(m,'learned',a) for m in range(4)])
    for a,name in zip('outer triple gate recent exact'.split(),['Outer product','Triples','Gated Delta','Latest nearest','Exact equality']):
        table(name,[get(3,e,a) for e in ('raw','center','learned','canonical')]+[get(3,'canonical',a,'chain')])
    assert [get(3,'canonical','triple',k) for k in ['fix','hurt','leave_one_out_min_delta']]==[6,2,0]
    assert [get(3,'canonical','triple',k,'0.05') for k in ['fix','hurt']]==[6,7]
    assert [get(3,'learned','triple',k) for k in ['fix','hurt','worst_hits']]==[105,91,17]
    assert [get(3,'learned','exact',k) for k in ['kept','never']]==[0,96]
    assert [get(3,'canonical',a) for a in ('pair','offset')]==[841,762]
    v=rows('transfer.csv')
    assert len(v)==1056
    d={(r['task'],r['seed'],r['encoder']):r for r in v if r['memory']=='exact'}
    for lang,want in [('directed',[266,250,57,73]),('separate',[192,296,140,36])]:
        stats=[0]*4
        for seed in range(3100,3116):
            x,y,z=[d[lang,str(seed),e] for e in ('learned','unordered','canonical')]
            assert z['answer']==x['truth']==y['truth']==z['truth']
            for a,b,c in zip(x['answer'],y['answer'],z['truth']):
                for i,j in enumerate([a==c,b==c,a!=c==b,a==c!=b]): stats[i]+=j
        assert stats==want
    cubes=rows('cube.csv')
    def trial(dim):
        v=[r for r in cubes if r['feature']=='outer' and int(r['d'])==dim and float(r['eta'])==0.]
        return [int(r['capacity_or_match']) for r in v],sum(int(r['correct']) for r in v)
    assert trial(128)==([7,7,8,7],49152)
    assert trial(32)==([0]*4,223877)
    assert all(int(r['capacity_or_match'])==0 for r in cubes if r['eta']=='0.28' or r['feature']=='prefix32' or r['d']=='32')
    assert all(int(r['capacity_or_match'])==1 for r in cubes if r['feature']=='full' and r['d']!='32' and r['eta']=='0.05')
    assert len(rows('timing.csv'))==44
    for name in ('pair','offset'):
        mins=[float(r['min_own']) for r in cubes if r['feature']==name and r['eta']=='0.28']
        assert len(mins)==12 and max(mins)<.56
    grid=rows('grid.csv')
    assert len(grid)==288 and len(rows('grid_answers.csv'))==4608
    for entry in grid:
        for x,y,p in [('pair','neutral','PN'),('pair','offset','PO'),('neutral','offset','NO')]:
            assert int(entry[y])-int(entry[x])==int(entry['fix_'+p])-int(entry['hurt_'+p])
        if entry['mode']=='3' and entry['eta']=='0.0':
            label={'canonical':'Rules','learned':'Fitted'}.get(entry['encoder'])
            if label and entry['wt']==('0.45' if label=='Rules' else '0.65') and entry['rt']!='0.64':
                table(label,[entry[k] for k in 'wt rt pair neutral offset fix_NO hurt_NO'.split()])
    fs=rows('finite.csv')
    assert len(fs)==48
    for d in [4096,5632,16384,65536,98304,131072]:
        row=[v for v in fs if int(v['d'])==d]
        assert [x['kernel'] for x in row]==['plain','shift']
        table(format(d,','),[v['safe']+' / '+v['fail'] for v in row])
    print('All four paper tables, contrasts, transfer and sign diagnostics checked.')
def run(*args,capture=False):
    print('Running',*map(str,args),flush=True)
    return subprocess.run([sys.executable,'-B',*map(str,args)],check=True,
                          stdout=subprocess.PIPE if capture else None,text=True).stdout
def replay(full):
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        out=Path(temp)
        saved=ROOT/'results'
        run('oracle_check.py')
        if full:
            check=run('check.py',capture=True)
            assert check== (saved/'check.txt').read_text()
            run('inventory.py','lock',out)
            got,ref=[json.loads((p/'locked.json').read_text()) for p in (out,saved)]
            for k in ['grid','materials','parameters']: assert got[k]==ref[k],k
            assert max(abs(x-y) for x,y in zip(got['gate'],ref['gate']))<1.e-8
            run('inventory.py','test',out)
            run('cube.py',out/'cube.csv')
            run('transfer.py',out/'transfer.csv')
            run('grid_audit.py',out)
            run('finite.py',out)
            run('certificate.py',out)
        else:
            for k in ('answers.csv','locked.json'): shutil.copyfile(saved/k,out/k)
        run('summarize.py',out)
        keys=['summary.csv','failures.csv']
        if full: keys+=['answers.csv','transfer.csv','cube.csv','grid.csv','grid_answers.csv','bounds.txt','loads.csv','finite.csv']
        for k in keys:
            assert (saved/k).read_bytes()==(out/k).read_bytes(),k
        print('Reproduced',', '.join(keys))
if __name__=='__main__':
    opt=sys.argv[1:]
    assert opt in ([],['full'],['manifest'])
    integrity()
    if opt!=['manifest']:
        report()
        replay(bool(opt))
