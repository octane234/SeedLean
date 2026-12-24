"""Deterministic source-only regeneration of trace and formal evidence."""
import json
from pathlib import Path
import seedlean_refine as r
H=Path(__file__).resolve().parent
out={}
for name,file,targets in [('identity','demo.sld',['identity']),('demo','demo.sld',[]),('add_comm','arithmetic.sld',['add_comm']),('arithmetic','arithmetic.sld',[])]:
    p=(H/file).read_bytes(); tr=r.generate(p,targets); b=r.encode(tr); res=r.verify(p,r.decode(b),targets); src,audits=r.formal_source(p,tr,targets); comp=r.compare_operations(p,tr,targets)
    out[name]={'trace_sha256':r.sha(b),'source_sha256':r.sha(src),'trace_bytes':len(b),'source_bytes':len(src),'result':res,'differential':comp,'new_axiom_audits':audits}
print(json.dumps(out,sort_keys=True,indent=2))
