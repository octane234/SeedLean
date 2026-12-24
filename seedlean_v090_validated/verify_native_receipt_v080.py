#!/usr/bin/env python3
"""Replay consistency checks on the archived Windows receipt, without running Lean.
An unsigned transcript is historical evidence, not an independent attestation.
"""
import hashlib
import json
import math
import sys
from pathlib import Path

import dependent_audit as audit

H = Path(__file__).resolve().parent
RECEIPT = "windows_dependent_v080_typeprobe.json"
RECEIPT_SHA256 = "389c398c9f13fd0fa316056f21a7b2908a0d45721217f573adbf90a47548d419"
SOURCE_SHA256 = "4e43ed9cff96157aa809ebbc72bbd254819f93ff26d7f8813ca412795fb6d317"
SOURCE_BYTES = 156055
LEAN_VERSION = "Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def need(ok, message):
    if not ok:
        raise ValueError(message)


def check_record(rec, src):
    need(len(src) == SOURCE_BYTES and sha(src) == SOURCE_SHA256,
         "corrected source identity")
    need(rec["source_sha256"] == sha(src) and rec["source_bytes"] == len(src),
         "receipt source identity")
    need(rec["version"] == "0.8" and rec["lean_version"] == LEAN_VERSION,
         "version binding")
    need(rec["dependent_specification"] == "ACCEPT" and
         rec["python_implementation_soundness"] == "UNPROVEN" and
         rec["external_meaning"] == "UNVERIFIED", "status contract")
    need(type(rec["elapsed_s"]) in (int, float) and
         math.isfinite(rec["elapsed_s"]) and 0 < rec["elapsed_s"] <= 420,
         "elapsed time contract")
    need(rec["baseline_theorems"] == list(audit.fa.THEOREMS) and
         rec["dependent_theorems"] == list(audit.THEOREMS),
         "ordered theorem identity")
    need(rec["dependent_examples"] == 105 ==
         len(list(audit.fx.inference_cases())) + len(list(audit.fx.admissions())),
         "dependent example count")
    out, err = (rec[k + "_utf8"].encode("utf8") for k in ("stdout", "stderr"))
    need(sha(out) == rec["stdout_sha256"] and sha(err) == rec["stderr_sha256"],
         "transcript hash")
    # Successful exit is reported by the receipt, not observed in this replay.
    amap = audit.validate_native(0, out, err)
    need(amap == rec["axioms"] and len(amap) == 51,
         "axiom map mismatch")
    need(all("sorryAx" not in a for a in amap.values()), "sorryAx")
    return {
        "version": "0.8",
        "historical_native_dependent_specification": "ACCEPT",
        "receipt_consistency": "ACCEPT",
        "native_execution_repeated_here": False,
        "receipt_is_cryptographic_attestation": False,
        "source_sha256": sha(src),
        "source_bytes": len(src),
        "baseline_theorems": len(audit.fa.THEOREMS),
        "dependent_theorems": len(audit.THEOREMS),
        "baseline_examples": 233,
        "dependent_examples": rec["dependent_examples"],
        "total_axiom_audits": len(amap),
        "axiom_free_theorems": sum(not a for a in amap.values()),
        "new_axiom_free_theorems": sum(not a for n, a in amap.items()
                                     if n.startswith("SeedLeanFormal.Dependent080.")),
        "sorryAx_dependent_theorems": sum("sorryAx" in a for a in amap.values()),
        "elapsed_s_reported": rec["elapsed_s"],
        "lean_version_reported": rec["lean_version"],
        "python_implementation_soundness": "UNPROVEN",
        "general_dependent_soundness": "UNPROVEN",
        "external_meaning": "UNVERIFIED",
    }


def verify():
    with (H / RECEIPT).open("rb") as f:
        data = f.read(65537)
    need(len(data) <= 65536 and sha(data) == RECEIPT_SHA256,
         "archived receipt identity")
    rec = json.loads(data, object_pairs_hook=audit.r.no_duplicates)
    src = audit.source_bytes()
    need((H / "SeedLean080_DependentAudit.lean").read_bytes() == src,
         "combined source differs from regenerated source")
    report = check_record(rec, src)
    report["receipt_sha256"] = sha(data)
    return report


if __name__ == "__main__":
    try:
        print(json.dumps(verify(), sort_keys=True, indent=2))
    except (ValueError, KeyError, TypeError, AttributeError, OSError,
            audit.r.Failure, audit.r.Abstain) as ex:
        print("NO ACCEPT:", ex, file=sys.stderr)
        sys.exit(1)
