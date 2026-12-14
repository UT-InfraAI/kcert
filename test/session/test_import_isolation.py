"""Import-isolation and unit tests for kcert's internal parser/literal helpers."""
from __future__ import annotations

import ast
from pathlib import Path
import subprocess
import sys
import unittest

from kcert._floating_literals import floating_literal_bits
from kcert._mlir_parser import ConversionError, Parser, convert_canonical

ROOT = Path(__file__).resolve().parents[2]
KCERT_DIR = ROOT / "kcert"

CANONICAL_KERNEL = '''"builtin.module"() ({
  "gpu.module"() <{sym_name = "device"}> ({
    "gpu.func"() <{function_type = (memref<4xf32>) -> ()}> ({
    ^bb0(%arg0: memref<4xf32>):
      %zero = "arith.constant"() <{value = 0.000000e+00 : f32}> : () -> f32
      %cmp = "arith.cmpf"(%zero, %zero) <{fastmath = #arith.fastmath<none>, predicate = 5 : i64}> : (f32, f32) -> i1
      "gpu.return"() : () -> ()
    }) {gpu.kernel, sym_name = "k", workgroup_attributions = 0 : i64} : () -> ()
  }) : () -> ()
}) {gpu.container_module} : () -> ()'''


class KcertImportIsolationTests(unittest.TestCase):
    def test_kcert_imports_no_runtime_compiler(self):
        modules = [
            "kcert",
            "kcert._floating_literals",
            "kcert._mlir_parser",
            "kcert.build",
            "kcert.contract",
            "kcert.diagnostics",
            "kcert.launch",
            "kcert.program",
            "kcert.recipe",
            "kcert.session",
            "kcert.subgraphs",
            "kcert.worker",
            "kcert.synthesize",
            "kcert.synthesize.same_index",
            "kcert.synthesize.horizontal",
            "kcert.synthesize.expand",
        ]
        script = (
            "import importlib, sys\n"
            f"for mod in {modules!r}:\n"
            "    importlib.import_module(mod)\n"
            "bad = [m for m in sys.modules if m == 'runtime.compiler' or m.startswith('runtime.compiler.')]\n"
            "assert not bad, f'kcert loaded legacy runtime.compiler modules: {bad}'\n"
        )
        res = subprocess.run(
            [sys.executable, "-c", script],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr or res.stdout)

    def test_no_static_runtime_compiler_imports_in_kcert(self):
        offenders: list[str] = []
        for path in sorted(KCERT_DIR.rglob("*.py")):
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        if alias.name == "runtime.compiler" or alias.name.startswith("runtime.compiler."):
                            offenders.append(f"{path.relative_to(ROOT)}:{node.lineno}: import {alias.name}")
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    if mod == "runtime.compiler" or mod.startswith("runtime.compiler."):
                        offenders.append(f"{path.relative_to(ROOT)}:{node.lineno}: from {mod} import ...")
        self.assertEqual(offenders, [], msg=f"Found forbidden runtime.compiler imports:\n" + "\n".join(offenders))

    def test_moved_floating_literals_and_mlir_parser(self):
        self.assertEqual(floating_literal_bits("0.01", "f32"), 0x3C23D70A)
        self.assertEqual(floating_literal_bits("0.01", "f16"), 0x211F)
        self.assertEqual(floating_literal_bits("0x7FA12345", "f32"), 0x7FA12345)
        self.assertEqual(floating_literal_bits("-0e9", "f16"), 0x8000)
        with self.assertRaises(ValueError):
            floating_literal_bits("0x10000", "f16")
        with self.assertRaises(ValueError):
            floating_literal_bits("1.0", "f64")

        parsed = convert_canonical(CANONICAL_KERNEL)
        self.assertEqual(parsed["kernel_symbol"], "k")
        self.assertEqual(parsed["parameters"], [[0, "memref<4xf32>"]])
        self.assertEqual(
            parsed["body"]["operations"][0]["attributes"]["value"],
            {"kind": "floating", "raw": 0, "type": "f32"},
        )
        self.assertEqual(
            parsed["body"]["operations"][1]["attributes"]["predicate"],
            {"kind": "floating_predicate", "value": 5},
        )
        with self.assertRaises(ConversionError):
            convert_canonical(CANONICAL_KERNEL.replace("fastmath<none>", "fastmath<nnan>"))
        with self.assertRaises(ConversionError):
            Parser(CANONICAL_KERNEL.replace("memref<4xf32>", "f64")).operation()
        with self.assertRaises(ConversionError):
            convert_canonical(CANONICAL_KERNEL + " trailing")


if __name__ == "__main__":
    unittest.main()
