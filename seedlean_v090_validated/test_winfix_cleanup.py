"""Regression controls for live exception tracebacks and open file handles."""
import os
import sqlite3
import tempfile
import unittest
from pathlib import Path
import seedlean_refine_stream as x
import seedlean_refine as r

H = Path(__file__).resolve().parent
DEMO = (H / 'demo.sld').read_bytes()
IDENTITY = H / 'identity_refinement.srx'

def tracked_fds():
    """Linux-only corroboration: deleted-open SQLite files still count."""
    folder = Path('/proc/self/fd')
    if not folder.is_dir():
        return set()
    result = set()
    for fd in folder.iterdir():
        try:
            name = os.readlink(fd)
        except FileNotFoundError:
            continue
        if 'seedlean072_' in name or 'seedlean072_cleanup_' in name:
            result.add((fd.name, name))
    return result

class CleanupTests(unittest.TestCase):
    def reject_without_leak(self, expected, action):
        before = tracked_fds()
        try:
            action()
        except expected as e:
            # Keep the exception and traceback alive during the check.
            self.assertIsNotNone(e.__traceback__)
            self.assertEqual(tracked_fds() - before, set())
            return
        self.fail('expected rejection or abstention')

    def test_abstention_with_live_traceback(self):
        self.reject_without_leak(r.Abstain, lambda: x.verify(DEMO, IDENTITY, ['identity'], limit=1))

    def test_reject_with_live_traceback(self):
        with tempfile.TemporaryDirectory(prefix='seedlean072_cleanup_') as td:
            path = Path(td) / 'invalid.srx'
            # Forge a rule occurrence with the wrong context.
            trace = r.decode((H / 'identity_refinement.slr').read_bytes())
            next(row for group in trace['groups'] for row in group[-1] if row[0] == 'var')[1] = []
            with path.open('wb') as f:
                x.write_records(x.rows_for(trace), f)
            self.reject_without_leak(r.Failure, lambda: x.verify(DEMO, path, ['identity']))

    def test_decoder_failure_releases_input(self):
        with tempfile.TemporaryDirectory(prefix='seedlean072_cleanup_') as td:
            path = Path(td) / 'duplicate.srx'
            rows = list(x.rows_for(r.decode((H / 'identity_refinement.slr').read_bytes())))
            j = next(i for i, row in enumerate(rows) if row[0] == 't')
            rows.insert(j, rows[j])
            with path.open('wb') as f:
                x.write_records(rows, f)
            self.reject_without_leak(sqlite3.IntegrityError, lambda: x.verify(DEMO, path, ['identity']))

    def test_render_abstention_with_live_traceback(self):
        with tempfile.TemporaryDirectory(prefix='seedlean072_cleanup_') as td:
            path = Path(td) / 'full.lean'
            x.source(DEMO, IDENTITY, path, ['identity'])
            limit = path.read_bytes().index(b'theorem rp0_0') + 4
            out = Path(td) / 'incomplete.lean'
            self.reject_without_leak(r.Abstain, lambda: x.source(DEMO, IDENTITY, out, ['identity'], source_limit=limit))
            self.assertFalse(out.exists())
