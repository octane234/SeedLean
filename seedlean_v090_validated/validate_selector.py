"""Reproduce the final size-hint selector across the library and scale workloads."""
import json,platform,tempfile
from pathlib import Path
import seedlean as s,seedlean_dag as d,seedlean_meta as a
from benchmark_stream import source_for
from benchmark_dag import measure
HERE=Path(__file__).resolve().parent

def main():
    out={'python':platform.python_version(),'platform':platform.platform(),'method':'final heuristic 512*unique nodes + 32*wire bytes; 512 KiB hint, not a memory guarantee; calibrated on the same workload families, not held-out validation; single timing and memory trial','fixtures':{}}
    with tempfile.TemporaryDirectory() as td:
        files={n:HERE/(n+'.sld') for n in ('demo','arithmetic','add_comm')}
        for scale in (128,512,2048):
            for kind in ('repeat','chain','fanout'):
                n=f'{kind}_{scale}'; path=Path(td)/(n+'.sld'); env=dict(s.declaration(x) for x in s.forms(source_for(kind,scale).splitlines())); path.write_bytes(d.encode(env)); files[n]=path
        for name,path in files.items():
            c=a.Contract(); fn=lambda:a.verify(path,c,mode='auto',fingerprints=False); q=fn(); explicit=a.verify(path,c,mode=q['mode'],fingerprints=False); assert q['work_units']==explicit['work_units'] and q['declarations']==explicit['declarations']; out['fixtures'][name]={'route':q['mode'],'estimate_B':q['full_estimate_B'],'measurement':measure(fn,1,1),'work_units':q['work_units']}
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
