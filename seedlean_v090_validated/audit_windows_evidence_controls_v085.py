"""Adversarial controls on in-memory copies of the actual receipt."""
import copy,json
import verify_windows_evidence_v085 as v
import inversion_audit as a
import inversion_audit_fixture_hotfix085 as h
import seedlean_refine as r
def controls():
    rec=a.jsonload(v.H/v.RECEIPT);v.receipt_evidence(rec);results={}
    def reject(name,mutate):
        x=copy.deepcopy(rec);mutate(x)
        try:v.receipt_evidence(x)
        except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError) as e:
            results[name]={'status':'ABSTAIN' if isinstance(e,r.Abstain) else 'REJECT','reason':str(e)}
        else:raise AssertionError('accepted mutation: '+name)
    def editlog(x,i,s):
        q=x['stages'][i];q['stdout_utf8']+=s;q['stdout_sha256']=r.sha(q['stdout_utf8'].encode())
    reject('missing_final_stage',lambda x:x['stages'].pop())
    reject('duplicate_stage',lambda x:x['stages'].__setitem__(3,copy.deepcopy(x['stages'][2])))
    reject('wrong_lean',lambda x:x.__setitem__('lean_version','Lean (version 4.36.0, synthetic)'))
    reject('original_failed_plan',lambda x:x.__setitem__('plan',h.ORIGINAL_PLAN()[0]))
    reject('source_drift',lambda x:x['plan'].__setitem__('source_sha256','0'*64))
    reject('final_source_drift',lambda x:x['stages'][-1].__setitem__('source_sha256',h.ORIGINAL_PLAN()[0]['stages'][-1]['source_sha256']))
    reject('module_drift',lambda x:x['stages'][2].__setitem__('core_olean_sha256','0'*64))
    reject('log_digest_drift',lambda x:x['stages'][1].__setitem__('stdout_sha256','0'*64))
    reject('incomplete_fixture',lambda x:x['stages'][-1].__setitem__('examples',7))
    reject('nonzero_final_exit',lambda x:x['stages'][-1].__setitem__('returncode',1))
    reject('warning_with_valid_log_digest',lambda x:editlog(x,-1,'\nTest.lean:1:1: warning: injected\n'))
    reject('extra_marker_with_valid_log_digest',lambda x:editlog(x,-1,'\nSEEDLEAN_TEST_INJECTED\n'))
    reject('sorryAx_with_valid_log_digest',lambda x:editlog(x,0,"\n'SeedLeanFormal.test' depends on axioms: [sorryAx]\n"))
    reject('unapproved_axiom_with_valid_log_digest',lambda x:editlog(x,0,"\n'SeedLeanFormal.test' depends on axioms: [invented]\n"))
    reject('audit_map_drift',lambda x:x['axioms'].pop(next(iter(x['axioms']))))
    reject('pi_injectivity_overclaim',lambda x:x.__setitem__('pi_injectivity','ACCEPT'))
    reject('regularity_scope_overclaim',lambda x:x.__setitem__('typing_regularity','ACCEPT_UNRESTRICTED'))
    reject('raw_subject_reduction_overclaim',lambda x:x.__setitem__('general_raw_subject_reduction','ACCEPT'))
    reject('python_soundness_overclaim',lambda x:x.__setitem__('python_implementation_soundness','ACCEPT'))
    reject('external_meaning_overclaim',lambda x:x.__setitem__('external_meaning','ACCEPT'))
    reject('total_elapsed_drift',lambda x:x.__setitem__('total_native_elapsed_s',0))
    return dict(version='0.8.5',mutations=len(results),all_rejected_or_abstained=True,controls=results,synthetic_only=True)
if __name__=='__main__':print(json.dumps(controls(),sort_keys=True,indent=2))
