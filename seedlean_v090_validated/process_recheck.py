"""Regenerate process high-water trials without changing traced/timing results."""
import json,tempfile
from pathlib import Path
import seedlean as s,seedlean_dag as d,seedlean_stream as m
import benchmark_stream as b
for file in ('library_benchmark.json','scaling_benchmark.json'):
    data=json.loads(Path(file).read_text()); data['rss_method']='Linux /proc/self/status VmHWM; Windows PeakWorkingSetSize; other platforms portable ru_maxrss'
    data['rss_rechecked']=True
    with tempfile.TemporaryDirectory() as td:
        p=Path(td)
        for name,f in data['fixtures'].items():
            src=b.HERE/(name+'.sl')
            if not src.exists():
                kind,n=name.split('_'); src=p/(name+'.sl'); src.write_bytes(b.source_for(kind,int(n)).encode())
            k=s.load(src); dp=p/(name+'.sld'); sp=p/(name+'.sls'); dp.write_bytes(d.encode(k.env)); m.write_stream(k.env,sp)
            assert f['stream_sha256']==__import__('hashlib').sha256(sp.read_bytes()).hexdigest()
            f['dag_process_original_ru_maxrss']=f['dag_process']; f['stream_process_original_ru_maxrss']=f['stream_process']
            f['dag_process']=b.process('dag',dp,32); f['stream_process']=b.process('stream',sp,32)
            print(name,f['dag_process'],f['stream_process'])
    Path(file).write_text(json.dumps(data,indent=2)+'\n')
