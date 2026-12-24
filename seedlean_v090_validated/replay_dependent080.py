"""Reconstruct every original theorem closure and audit it independently."""
import json
import tempfile
from pathlib import Path
import seedlean_refine as r
import seedlean_refine_stream as stream
import seedlean_dependent as d
import formal_audit as fa

H=Path(__file__).resolve().parent

def replay():
    parent=r.read(H/'arithmetic.sld')
    frozen=fa.frozen_fps()
    full=d.verify(parent,H/'arithmetic_refinement.srx')
    r.need(full['refinement']['fingerprints']==frozen,'full fingerprints')
    exact=[]; abstentions=[]; results={}
    with tempfile.TemporaryDirectory(prefix='seedlean080_replay_') as td:
        for name,digest in frozen.items():
            path=Path(td)/'closure.srx'
            trace=r.generate(parent,[name])
            with path.open('wb') as w: stream.write_records(stream.rows_for(trace),w)
            del trace
            out=d.verify(parent,path,[name]); path.unlink()
            r.need(out['refinement']['fingerprints'][name]==digest,'closure fingerprint')
            results[name]={'declarations':out['refinement']['declarations'],'rows':out['refinement']['rows'],
                           'scope_counts':out['counts'],'stream_sha256':out['refinement']['stream_sha256']}
            try:
                ex=d.exact_verify(parent,[name])
                r.need(ex['fingerprints'][name]==digest,'exact closure fingerprint')
                exact.append(name)
            except r.Abstain as e:
                abstentions.append({'target':name,'reason':str(e)})
    return {'version':d.VERSION,'full':full,'closures':results,'all_fingerprints_match':True,
            'exact_supported_closures':exact,'exact_abstentions':abstentions,
            'native_dependent_status':'UNVERIFIED','python_implementation_soundness':'UNPROVEN'}
if __name__=='__main__': print(json.dumps(replay(),sort_keys=True,indent=2))
