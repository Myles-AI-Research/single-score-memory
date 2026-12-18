"""Optional local measurements, separate from locked scoring. Never times training."""
import inventory as t
from pathlib import Path
import sys,json,tracemalloc,time,statistics as st,csv
def main(out):
    ref=Path(__file__).resolve().parent/'results'
    lock=json.loads((ref/'locked.json').read_text())
    t.GATE=t.np.array(lock['gate'])
    ans=list(csv.DictReader((ref/'answers.csv').open()))
    h,q=t.episode(2,1101,3)
    texts=[k[0] for k in q]
    def profile(call):
        val=call()
        raw=[]
        for _ in range(7):
            start=time.perf_counter_ns()
            call()
            raw.append(time.perf_counter_ns()-start)
        tracemalloc.start()
        call()
        peak=tracemalloc.get_traced_memory()[1]
        tracemalloc.stop()
        return val,[round(st.median(raw)/1e6,3),peak]
    with open(out,'w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['encoder','memory','parse_ms','parse_peak','replay_ms','replay_peak','full_ms','full_peak'])
        for e in t.ENCS:
            data,pre=profile(lambda:t.parse(h,texts,e))
            for a in t.MODELS:
                perf=lock['grid'][f'3/{e}/{a}/0.0']
                pair=t.grid(a)[perf.index(max(perf))]
                run=lambda d:t.replay(*d,a,pair,0.,1101)
                v,online=profile(lambda:run(data))
                y,end=profile(lambda:run(t.parse(h,texts,e)))
                assert v==y
                row=next(r for r in ans if (r['mode'],r['encoder'],r['memory'],r['eta'],r['seed'])==
                         ('3',e,a,'0.0','1101'))
                assert row['answers']==''.join('-0+'[i+1] for i in v)
                w.writerow([e,a,*pre,*online,*end])
if __name__=='__main__': main(sys.argv[1])
