#!/usr/bin/env python3
"""Build a platform wheel for KCert bundling the compiled native `source_core` checker.

Usage:
    python3 scripts/build_wheel.py --source-core outputs/public-native/source_core --out-dir dist

This temporarily stages `kcert/_bin/source_core` (executable), builds a platform-tagged
wheel via `pip wheel` / `python -m build`, records `SHA256SUMS.txt` alongside the wheel,
and cleans up `kcert/_bin/` afterwards so the source checkout stays clean.
"""
from __future__ import annotations

import argparse
import base64
import csv
import hashlib
import io
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import zipfile


ROOT = Path(__file__).resolve().parents[1]
BIN_DIR = ROOT / "kcert" / "_bin"
DOCS_PINS = ROOT / "docs" / "toolchain_pins.json"
RUNTIME_PINS = ROOT / "runtime" / "toolchain_pins.json"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def record_digest(data: bytes) -> tuple[str, str]:
    """Return PEP 427 RECORD (hash, size) strings for ``data``."""
    digest = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=").decode("ascii")
    return f"sha256={digest}", str(len(data))


def detect_glibc_version(binary: Path) -> tuple[int, int] | None:
    """Return the highest required GLIBC_(major.minor) symbol version of an ELF binary."""
    for cmd in (["objdump", "-T", str(binary)], ["readelf", "-V", str(binary)]):
        if shutil.which(cmd[0]) is None:
            continue
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode != 0:
            continue
        versions = [
            (int(maj), int(min_))
            for maj, min_ in re.findall(r"GLIBC_(\d+)\.(\d+)", proc.stdout)
        ]
        if versions:
            return max(versions)
    return None


def default_platform_tag(binary: Path | None = None) -> str:
    machine = platform.machine().lower()
    arch = "x86_64" if machine in ("x86_64", "amd64") else ("aarch64" if machine in ("aarch64", "arm64") else machine)
    if arch in ("x86_64", "aarch64"):
        glibc = detect_glibc_version(binary) if binary and binary.is_file() else None
        if glibc is not None:
            return f"manylinux_{glibc[0]}_{glibc[1]}_{arch}"
        return f"manylinux_2_35_{arch}"
    return f"linux_{machine}"


def retag_wheel(wheel_path: Path, platform_tag: str) -> Path:
    """Retag a pure-Python setuptools wheel with the native binary's platform tag."""
    parts = wheel_path.name[:-4].split("-")
    if len(parts) < 5:
        raise ValueError(f"Unexpected wheel filename: {wheel_path.name}")
    parts[-1] = platform_tag
    new_path = wheel_path.with_name("-".join(parts) + ".whl")
    tmp_path = wheel_path.with_suffix(".whl.tmp")

    updated_records: dict[str, tuple[str, str]] = {}
    record_entry: tuple[zipfile.ZipInfo, bytes] | None = None

    with zipfile.ZipFile(wheel_path, "r") as zin, zipfile.ZipFile(tmp_path, "w", compression=zipfile.ZIP_DEFLATED) as zout:
        for info in zin.infolist():
            data = zin.read(info.filename)
            if info.filename.endswith(".dist-info/RECORD"):
                record_entry = (info, data)
                continue
            if info.filename.endswith(".dist-info/WHEEL"):
                lines = []
                for line in data.decode("utf-8").splitlines():
                    if line.startswith("Root-Is-Purelib:"):
                        lines.append("Root-Is-Purelib: false")
                    elif line.startswith("Tag:"):
                        prefix = line.rsplit("-", 1)[0]
                        lines.append(f"{prefix}-{platform_tag}")
                    else:
                        lines.append(line)
                data = ("\n".join(lines) + "\n").encode("utf-8")
                updated_records[info.filename] = record_digest(data)
            zout.writestr(info, data)

        if record_entry is not None:
            rec_info, rec_data = record_entry
            rows = list(csv.reader(io.StringIO(rec_data.decode("utf-8"))))
            buf = io.StringIO()
            writer = csv.writer(buf, lineterminator="\n")
            for row in rows:
                if row and row[0] in updated_records:
                    digest, size = updated_records[row[0]]
                    writer.writerow([row[0], digest, size])
                else:
                    writer.writerow(row)
            zout.writestr(rec_info, buf.getvalue().encode("utf-8"))

    wheel_path.unlink()
    tmp_path.replace(new_path)
    return new_path


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Build a platform-tagged KCert wheel bundling source_core.")
    p.add_argument(
        "--source-core",
        type=Path,
        default=ROOT / "outputs/public-native/source_core",
        help="Path to the compiled native source_core binary.",
    )
    p.add_argument("--out-dir", type=Path, default=ROOT / "dist", help="Output directory for wheel + SHA256SUMS.txt.")
    p.add_argument("--platform-tag", default=None, help="Wheel platform tag (auto-detected from source_core GLIBC if omitted).")
    args = p.parse_args(argv)

    src = args.source_core.resolve()
    if not src.is_file():
        print(f"ERROR: source_core binary not found at {src}", file=sys.stderr)
        return 1
    platform_tag = args.platform_tag or default_platform_tag(src)

    if not RUNTIME_PINS.is_file() or RUNTIME_PINS.read_bytes() != DOCS_PINS.read_bytes():
        print(
            f"ERROR: {RUNTIME_PINS.relative_to(ROOT)} is missing or out of sync with {DOCS_PINS.relative_to(ROOT)}",
            file=sys.stderr,
        )
        return 1

    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    core_sha = sha256_file(src)

    staged = BIN_DIR / "source_core"
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    had_build_dir = (ROOT / "build").exists()
    had_egg_info = (ROOT / "kcert.egg-info").exists()
    try:
        shutil.copy2(src, staged)
        staged.chmod(staged.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        (BIN_DIR / "source_core.sha256").write_text(f"{core_sha}  source_core\n", encoding="utf-8")

        before = set(out_dir.glob("*.whl"))
        subprocess.run(
            [sys.executable, "-m", "pip", "wheel", "--no-deps", "--no-build-isolation", str(ROOT), "-w", str(out_dir)],
            check=True,
        )
        created = sorted(set(out_dir.glob("*.whl")) - before)
        if len(created) != 1:
            raise RuntimeError(f"Expected 1 new wheel in {out_dir}, found {created}")
        final_whl = retag_wheel(created[0], platform_tag)
    finally:
        if BIN_DIR.exists():
            shutil.rmtree(BIN_DIR)
        if not had_build_dir and (ROOT / "build").exists():
            shutil.rmtree(ROOT / "build")
        if not had_egg_info and (ROOT / "kcert.egg-info").exists():
            shutil.rmtree(ROOT / "kcert.egg-info")

    whl_sha = sha256_file(final_whl)
    sums = out_dir / f"SHA256SUMS-{platform_tag}.txt"
    sums.write_text(
        f"{whl_sha}  {final_whl.name}\n"
        f"{core_sha}  source_core ({platform_tag})\n",
        encoding="utf-8",
    )

    print(f"Built wheel: {final_whl}")
    print(f"  wheel sha256:       {whl_sha}")
    print(f"  source_core sha256: {core_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
