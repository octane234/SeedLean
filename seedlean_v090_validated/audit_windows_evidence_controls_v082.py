#!/usr/bin/env python3
"""Adversarial controls for receipt and benchmark consistency, not a new Lean run."""
import copy,json
import seedlean_refine as r
import verify_windows_evidence_v082 as v

def verify():
    receipt=v.read_pinned(v.RECEIPT,v.RECEIPT_SHA)
    bench=v.read_pinned(v.BENCH,v.BENCH_SHA)
    records={}
    def attempt(name,checker,data,change):
        ob=copy.deepcopy(data); change(ob)
        try: checker(ob)
        except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError) as e:
            records[name]={'status':'REJECTED_OR_ABSTAINED','reason':str(e)[-300:]}
        else: raise RuntimeError('unexpected acceptance '+name)
    attempt('source_hash',v.check_receipt,receipt,lambda a:a.update(source_sha256='0'*64))
    attempt('source_size',v.check_receipt,receipt,lambda a:a.update(source_bytes=1))
    attempt('wrong_lean',v.check_receipt,receipt,lambda a:a.update(lean_version='Lean (version 4.37.1)'))
    attempt('soundness_overclaim',v.check_receipt,receipt,lambda a:a.update(general_typed_substitution='PROVEN'))
    attempt('wrong_prev_receipt',v.check_receipt,receipt,lambda a:a.update(historical_v081_receipt_sha256='0'*64))
    attempt('wrong_count',v.check_receipt,receipt,lambda a:a['counts'].update(new_theorem_candidates=35))
    attempt('axiom_tamper',v.check_receipt,receipt,lambda a:a['axioms']['SeedLeanFormal.Naturality082.psub_comp'].append('sorryAx'))
    def transcript(a):
        a['stdout_utf8']=a['stdout_utf8'].replace('SEEDLEAN082_NATURALITY_FIXTURES_COMPLETE','')
        a['stdout_sha256']=r.sha(a['stdout_utf8'].encode())
    attempt('missing_marker_rehashed',v.check_receipt,receipt,transcript)
    def diagnostic(a):
        a['stderr_utf8']='warning: injected diagnostic'
        a['stderr_sha256']=r.sha(a['stderr_utf8'].encode())
    attempt('warning_rehashed',v.check_receipt,receipt,diagnostic)
    attempt('elapsed_zero',v.check_receipt,receipt,lambda a:a.update(elapsed_s=0))
    attempt('wrong_fixture',v.check_benchmark,bench,lambda a:a['fixtures'].pop('repeated_32'))
    attempt('wrong_work',v.check_benchmark,bench,lambda a:a['fixtures']['repeated_256']['deterministic']['fused'].update(logical_work=1))
    attempt('wrong_digest',v.check_benchmark,bench,lambda a:a['fixtures']['repeated_256']['deterministic']['fused'].update(result_sha256='0'*64))
    attempt('wrong_median',v.check_benchmark,bench,lambda a:a['fixtures']['repeated_256']['stages']['fused'].update(median_ms=1))
    attempt('wrong_trial_count',v.check_benchmark,bench,lambda a:a['fixtures']['repeated_256']['stages']['fused']['peak_trials_B'].pop())
    attempt('bad_process_memory',v.check_benchmark,bench,lambda a:a['fixtures']['repeated_256']['fresh_process']['fused']['after'].update(resident_B=10**12))
    return dict(version='0.8.2',controls=len(records),all_rejected_or_abstained=True,results=records,
        limitation='Internal consistency checks reject these mutations; evidence is not cryptographically authenticated and native execution is not replayed here.')
if __name__=='__main__': print(json.dumps(verify(),sort_keys=True,indent=2))
