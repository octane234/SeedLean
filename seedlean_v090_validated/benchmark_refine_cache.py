"""Arithmetic premise-cache sweep. One timing and traced allocation trial per capacity."""
import json,platform
from pathlib import Path
import seedlean_refine_stream as x
from benchmark_refine_stream import measure
H=Path(__file__).resolve().parent
p=(H/'arithmetic.sld').read_bytes(); w=H/'arithmetic_refinement.srx'
rows=[]
for c in (0,4,16,32,64):
    a=x.verify(p,w,capacity=c); rows.append({'capacity':c,'stats':a['premise_cache'],'peak_entries':a['premise_cache_peak'],'work':a['replay_work'],**measure(lambda:x.verify(p,w,capacity=c),1)})
print(json.dumps({'platform':platform.platform(),'python':platform.python_version(),'trials':1,'stream_sha256':x.file_sha(w),'rows':rows},indent=2,sort_keys=True))
