"""Independent process replay against the frozen v0.2 fingerprints."""
import hashlib,json,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
frozen={line.split()[0]:line.split()[1] for line in (here/'baseline_v02_arithmetic_results.txt').read_text().splitlines() if len(line.split())==2}
out=[]
for cap,memo in ((0,0),(32,0),(4,64),(32,64)):
    cmd=[sys.executable,str(here/'seedlean_stream.py'),'check',str(here/'arithmetic.sls'),'--env-entries',str(cap),'--infer-entries',str(memo)]
    raw=subprocess.check_output(cmd,text=True); r=json.loads(raw.split('\n',1)[1]); assert r['fingerprints']==frozen and r['work_units']==21596
    out.append({'env_entries':cap,'infer_entries':memo,'fingerprints':len(frozen),'work_units':r['work_units'],'reloads':r['reloads'],'stdout_sha256':hashlib.sha256(raw.encode()).hexdigest()})
print(json.dumps(out,indent=2))
