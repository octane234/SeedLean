"""Standalone negative controls for the archived evidence checker."""
import copy,json
import verify_windows_evidence_v081 as v
import seedlean_refine as r

def controls():
    rec=v.read_pinned(v.RECEIPT,v.RECEIPT_SHA); src=v.audit.source_bytes()
    win=v.read_pinned(v.BENCH,v.BENCH_SHA)
    cases=[]
    for label,key,val in [
        ('source digest','source_sha256','0'*64),
        ('status overclaim','general_typed_substitution','PROVEN'),
        ('version drift','lean_version','Lean (version 4.37.0, mock)'),
        ('missing theorem','new_theorems',rec['new_theorems'][:-1]),
        ('wrong axiom map','axioms',{}),
        ('transcript hash','stdout_utf8',rec['stdout_utf8']+'\n'),
        ('invalid time','elapsed_s',float('nan')),
    ]:
        q=copy.deepcopy(rec); q[key]=val; cases.append((label,v.check_receipt,(q,src)))
    for label,out in [
        ('missing marker',rec['stdout_utf8'].replace(v.audit.FIXTURES,'')),
        ('sorryAx',rec['stdout_utf8'].replace('propext','sorryAx',1)),
        ('warning',rec['stdout_utf8']+'\nwarning: example\n')
    ]:
        q=copy.deepcopy(rec); q['stdout_utf8']=out; q['stdout_sha256']=r.sha(out.encode())
        cases.append((label,v.check_receipt,(q,src)))
    for label,change in [
        ('benchmark counter',lambda q:q['fixtures']['large'].__setitem__('logical_work',123)),
        ('benchmark median',lambda q:q['fixtures']['small']['stages']['full_report'].__setitem__('median_ms',1)),
        ('benchmark RSS',lambda q:q['fixtures']['medium']['fresh_process']['full_report']['after'].__setitem__('peak_B',1))
    ]:
        q=copy.deepcopy(win); change(q); cases.append((label,v.check_benchmark,(q,)))
    result=[]
    for label,func,args in cases:
        try: func(*args)
        except (r.Failure,r.Abstain,ValueError) as e: result.append({'control':label,'result':'REJECT','reason':str(e)[:160]})
        else: raise RuntimeError('unexpected acceptance '+label)
    return {'tests':result,'all_rejected':True}

if __name__=='__main__': print(json.dumps(controls(),indent=2))
