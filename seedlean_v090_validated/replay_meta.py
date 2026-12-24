"""Independent clean-process route agreement against frozen 0.2 fingerprints."""
from pathlib import Path
import subprocess,sys,json,hashlib
HERE=Path(__file__).resolve().parent
pins=dict(line.split() for line in (HERE/'baseline_v02_arithmetic_results.txt').read_text().splitlines()[1:])
configs=[('full',[]),('disk',[]),('disk',['--env-entries','0']),('disk',['--env-entries','4','--infer-entries','16']),('auto',[]),('auto',['--full-hint-bytes','0'])]
rows=[]
for mode,args in configs:
    cmd=[sys.executable,str(HERE/'seedlean_meta.py'),'check',str(HERE/'arithmetic.sld'),'--mode',mode,*args]
    p=subprocess.run(cmd,capture_output=True,text=True,check=True); r=json.loads(p.stdout.split('\n',1)[1]); assert r['fingerprints']==pins and r['work_units']==21596
    rows.append({'requested':mode,'args':args,'selected':r['mode'],'work_units':r['work_units'],'theorems':r['theorems'],'fingerprint_map_sha256':hashlib.sha256(json.dumps(r['fingerprints'],sort_keys=True,separators=(',',':')).encode()).hexdigest(),'reloads':r['reloads']})
print(json.dumps(rows,indent=2))
