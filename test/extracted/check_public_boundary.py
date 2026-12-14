#!/usr/bin/env python3
"""Normal typed OCaml clients must not see the internal Candidate or table."""
from pathlib import Path
import subprocess
import tempfile
ROOT = Path(__file__).resolve().parents[2]
with tempfile.TemporaryDirectory() as tmp:
    control = Path(tmp) / "internal_control.ml"
    control.write_text("let internal = Kcert_core.SerialSourceStage (Obj.magic ())\n")
    result = subprocess.run(["ocamlc", "-I", str(ROOT / "outputs/private"), "-c", str(control)],
                            capture_output=True, text=True)
    if result.returncode:
        raise SystemExit("Boundary test must target an existing internal constructor:\n" + result.stderr)
    source = Path(tmp) / "forge.ml"
    source.write_text("let forged = Kcert_verified.Kcert_core.SerialSourceStage (Obj.magic ())\n")
    result = subprocess.run(["ocamlc", "-I", str(ROOT / "outputs/public"), "-c", str(source)],
                            capture_output=True, text=True)
    if result.returncode == 0 or "Unbound module Kcert_verified.Kcert_core" not in result.stderr:
        raise SystemExit("Sealed interface did not reject access to generated constructors:\n" + result.stderr)
    source.write_text("let forged : Kcert_verified.Public_source.handle = { owner = ref (); core = Obj.magic (); identity = \"forged\" }\n")
    result = subprocess.run(["ocamlc", "-I", str(ROOT / "outputs/public"), "-c", str(source)],
                            capture_output=True, text=True)
    if result.returncode == 0 or "Unbound record field owner" not in result.stderr:
        raise SystemExit("Source handles were not opaque:\n" + result.stderr)
print("Sealed interface: private constructors and source handle fields rejected")
