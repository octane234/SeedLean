"""Standalone adversarial controls for receipt consistency, no native Lean."""
import copy
import json
import verify_native_receipt_v080 as v

def controls():
    r = json.loads((v.H / v.RECEIPT).read_bytes())
    src = v.audit.source_bytes()
    def changed(field, value):
        c = copy.deepcopy(r)
        c[field] = value
        return c
    cases = [
        ('source hash', changed('source_sha256', '0'*64), src),
        ('source byte changed', r, src+b' '),
        ('unproven overclaim', changed('python_implementation_soundness','PROVEN'), src),
        ('missing theorem', changed('dependent_theorems',r['dependent_theorems'][:-1]), src),
        ('example count', changed('dependent_examples',104), src),
        ('wrong Lean', changed('lean_version','Lean (version 4.37.0, fake)'), src),
        ('hash mismatch', changed('stdout_utf8',r['stdout_utf8']+'\n'), src),
        ('axiom map mismatch', changed('axioms',{}), src),
        ('invalid time', changed('elapsed_s',float('nan')), src),
    ]
    for label, stdout in [
        ('missing marker',r['stdout_utf8'].replace(v.audit.FIXTURE_MARKER,'')),
        ('sorryAx',r['stdout_utf8'].replace('Quot.sound','sorryAx',1)),
        ('warning',r['stdout_utf8']+'\nwarning: declaration uses sorry\n')
    ]:
        c = changed('stdout_utf8', stdout)
        c['stdout_sha256'] = v.sha(stdout.encode())
        cases.append((label,c,src))
    results=[]
    for label, record, source in cases:
        try:
            v.check_record(record, source)
        except (ValueError, v.audit.r.Failure, v.audit.r.Abstain) as e:
            results.append({'control':label,'result':'REJECT','reason':str(e)[:200]})
        else:
            raise RuntimeError('unexpected acceptance '+label)
    return {'tests':results,'all_rejected':True}

if __name__ == '__main__':
    print(json.dumps(controls(),indent=2))
