"""Reject drift that could silently weaken a saved paper audit."""
import copy
import json
import tomllib
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import audit_poof


class PoofAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Run one real end-to-end check once, then reuse the freshly computed
        # immutable repo snapshots across negative receipt-mutation tests so we
        # do not re-hash hundreds of unchanged source files on every test case.
        cls.receipt = audit_poof.check()
        cls.evidence_snapshot = audit_poof.evidence(audit_poof.config_rows())
        cls.inventory_snapshot = audit_poof.source_inventory()

    def _patched_snapshots(self):
        return (
            patch.object(audit_poof, 'evidence', return_value=self.evidence_snapshot),
            patch.object(audit_poof, 'source_inventory', return_value=self.inventory_snapshot),
        )

    def check_bad_receipt(self, receipt, reason):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'receipt.toml'
            path.write_text(audit_poof.receipt_toml(receipt))
            p_ev, p_inv = self._patched_snapshots()
            with patch.object(audit_poof, 'RECEIPT', path), p_ev, p_inv:
                with self.assertRaisesRegex(ValueError, reason):
                    audit_poof.check()

    def test_removed_outline_entry_is_rejected(self):
        changed = copy.deepcopy(self.receipt)
        changed['headings'].pop()
        self.check_bad_receipt(changed, 'Saved outline differs')

    def test_removed_module_inventory_is_rejected(self):
        changed = copy.deepcopy(self.receipt)
        changed['source_file_inventory'].pop()
        self.check_bad_receipt(changed, 'Baseline or source inventory changed')

    def test_false_completeness_cannot_be_promoted(self):
        changed = copy.deepcopy(self.receipt)
        changed['whole_paper_implemented'] = True
        self.check_bad_receipt(changed, 'Unexpected receipt schema or completeness claim')

    def test_changed_local_evidence_is_rejected(self):
        changed = copy.deepcopy(self.receipt)
        name = next(iter(changed['local_evidence']))
        changed['local_evidence'][name]['sha256'] = '0' * 64
        self.check_bad_receipt(changed, 'Local source or reviewed scope changed')

    def test_removed_source_check_is_rejected(self):
        mapping = copy.deepcopy(self.receipt['source_checks'])
        mapping['paper_checks'].pop()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'checks.json'
            path.write_text(json.dumps(mapping))
            p_ev, p_inv = self._patched_snapshots()
            with patch.object(audit_poof, 'CHECKS', path), p_ev, p_inv:
                with self.assertRaisesRegex(ValueError, 'Source check coverage changed'):
                    audit_poof.check()

    def test_removed_closure_requirement_is_rejected(self):
        closure = copy.deepcopy(self.receipt['construction_closure'])
        closure['requirements'].pop()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'closure.json'
            path.write_text(json.dumps(closure))
            p_ev, p_inv = self._patched_snapshots()
            with patch.object(audit_poof, 'CLOSURE', path), p_ev, p_inv:
                with self.assertRaisesRegex(ValueError, 'Construction closure coverage changed'):
                    audit_poof.check()

    def test_unreviewed_original_paper_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            paper = Path(directory) / 'poof.scrbl'
            paper.write_text('@section{Unreviewed replacement}\n')
            with self.assertRaisesRegex(ValueError, 'Paper changed'):
                audit_poof.generate(paper)


if __name__ == '__main__':
    unittest.main()
