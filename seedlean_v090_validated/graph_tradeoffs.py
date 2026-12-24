"""Exact checked cache/reconstruction counters on adversarial graphs (no timing)."""
import json,tempfile
from pathlib import Path
from dataclasses import replace
import seedlean as s,seedlean_stream as m
from benchmark_stream import source_for
out={}
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    for kind in ('repeat','chain','fanout'):
        src=p/'x.sl'; src.write_bytes(source_for(kind,512).encode()); k=s.load(src); target=p/'x.sls'; m.write_stream(k.env,target)
        rows=[]
        for cap in (0,4,32,128):
            for policy in ('live','lru'):
                r=m.verify(target,replace(m.Contract(),env_entries=cap),policy,fingerprints=False)
                assert r['work_units']==k.total_steps
                rows.append({key:r[key] for key in ('policy','work_units','conservative_live_peak','env_cache_peak_entries','env_cache_peak_expanded','reloads','reload_bytes','dead_evictions') } | {'capacity':cap})
        out[kind]=rows
print(json.dumps(out,indent=2))
