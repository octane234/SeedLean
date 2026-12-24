"""Fresh subprocess deterministic replay of the nine-seed vectors."""
import subprocess,sys,json
import canonical_formal_fixtures as f
import seedlean_canonical as c
import seedlean_refine as r

def replay():
    return r.canonical([dict(seed=s,index=i,expression=x,value=n,output=c.normalize(x)) for s,i,x,n in f.vectors()])
if __name__=='__main__':
    if '--worker' in sys.argv:sys.stdout.buffer.write(replay());sys.exit(0)
    cmd=[sys.executable,__file__,'--worker']
    a=subprocess.check_output(cmd,timeout=120);b=subprocess.check_output(cmd,timeout=120)
    assert a==b
    print(json.dumps(dict(version='0.9.0',seed_range=list(range(101,110)),vectors=len(json.loads(a)),
        deterministic=True,fresh_processes=2,vector_sha256=r.sha(a),native='UNVERIFIED'),sort_keys=True,indent=2))
