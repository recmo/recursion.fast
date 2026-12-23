"""Small graph tests for the development Lean bundler."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from bundle import bundle, graph


class BundleTest(unittest.TestCase):
    def stage(self, modules, **options):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        src, out = base / "src", base / "out"
        (src / "lean").mkdir(parents=True)
        (src / "claim.json").write_text("{}")
        for m, source in modules.items():
            (src / "lean" / (m + ".lean")).write_text(source)
        with redirect_stdout(StringIO()):
            groups = bundle(src, out, **options)
        self.assertEqual((out / "claim.json").read_text(), "{}")
        graph(out / "lean")
        return groups, out / "lean"

    def test_external_dependencies(self):
        groups, dest = self.stage({
            "PackedEarly": "import Init\n",
            "UnifiedA": "import PackedEarly\ndef a := 1\n",
            "TerminalB": "import UnifiedA\ndef b := a\n",
            "PackedLate": "import TerminalB\n",
            "SparseC": "import PackedLate\n",
            "Solution": "import SparseC\n",
        })
        self.assertEqual(list(groups.values()), [["UnifiedA", "TerminalB"]])
        unit = next(iter(groups))
        self.assertEqual((dest / "PackedLate.lean").read_text(), f"import {unit}\n")
        body = (dest / (unit + ".lean")).read_text()
        self.assertNotIn("import PackedLate", body)
        self.assertIn("end ScopeUnifiedA", body)

    def test_private_declarations(self):
        groups, dest = self.stage({
            "JointA": "import Init\nprivate def x := 1\n",
            "UnifiedB": "import JointA\nprivate def y := 2\n",
            "TerminalC": "import UnifiedB\nprivate def y := 3\n",
            "Solution": "import TerminalC\nopen private x\n  from JointA\n",
        })
        self.assertEqual(groups, {})
        self.assertTrue((dest / "JointA.lean").exists())

    def test_independent_siblings_stay_separate_by_default(self):
        modules = {"UnifiedA": "import Init\n", "SparseB": "import Init\n",
                   "Solution": "import UnifiedA\nimport SparseB\n"}
        self.assertFalse(self.stage(modules)[0])
        self.assertEqual(len(self.stage(modules, chains=False)[0]), 1)
        self.assertFalse(self.stage(modules, chains=False, cap=10)[0])


if __name__ == "__main__":
    unittest.main()
