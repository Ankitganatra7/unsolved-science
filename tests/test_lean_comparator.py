"""End-to-end tests for the Lean CI checker, with optional Docker isolation."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
SELFTEST = ROOT / "formal" / "selftest"
sys.path.insert(0, str(ROOT / "tools"))
import lean_check  # noqa: E402


class Comparator(unittest.TestCase):
    def test_pinned_statement(self):
        sandbox = os.environ.get("UNSOLVED_LEAN_TEST_SANDBOX") == "1"
        if lean_check.lean_bin() is None and not sandbox:
            self.skipTest("Lean toolchain not installed")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            challenge = root / "formal" / "challenges" / "TEST-1.lean"
            challenge.parent.mkdir(parents=True)
            shutil.copyfile(SELFTEST / "ComparatorChallenge.lean", challenge)
            git = ["git", "-C", tmp, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid"]
            subprocess.run([*git, "init", "-q"], check=True)
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-qm", "Pin challenge"], check=True)
            base = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()

            # PR verification must use the base challenge even when the PR removes it.
            challenge.unlink()
            proofs = root / "submissions" / "solutions" / "TEST-1" / "artifacts"
            proofs.mkdir(parents=True)
            with patch.object(lean_check, "ROOT", root):
                solution = proofs / "Matching proof.lean"
                shutil.copyfile(SELFTEST / "ComparatorSolution.lean", solution)
                result = lean_check.check_file(solution, sandbox=sandbox, base=base)
                self.assertTrue(result.ok, result.errors)
                self.assertTrue(result.kernel_rechecked)
                self.assertTrue(any("matched the pinned" in n for n in result.notes), result.notes)
                cases = {
                    "FixedCase.lean": "theorem statement do not match",
                    "ExtraHypothesis.lean": "theorem statement do not match",
                    "ChangedDefinition.lean": "Const does not match",
                }
                for name, diagnostic in cases.items():
                    fixture = SELFTEST / "should_fail" / "comparator" / name
                    with self.subTest(fixture=name):
                        path = proofs / fixture.name
                        shutil.copyfile(fixture, path)
                        result = lean_check.check_file(path, sandbox=sandbox, base=base)
                        self.assertTrue(result.kernel_rechecked, result.errors)
                        self.assertFalse(result.ok)
                        self.assertIn(diagnostic, " ".join(result.errors))

                link = proofs / "Link.lean"
                link.symlink_to(solution.name)
                result = lean_check.check_file(link, static_only=True)
                self.assertFalse(result.ok)
                self.assertIn("without symlinks", " ".join(result.errors))

                subprocess.run([*git, "add", "."], check=True)
                subprocess.run([*git, "commit", "-qm", "Submit proofs"], check=True)
                self.assertIn(solution, lean_check.changed_lean(base))
                plan = root / "plan"
                self.assertEqual(lean_check.main(["--changed", base, "--plan", str(plan)]), 0)
                self.assertEqual(plan.read_text(encoding="utf-8"), "files=5\nmathlib=false\n")


if __name__ == "__main__":
    unittest.main()
