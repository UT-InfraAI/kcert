#!/usr/bin/env python3
"""Check the recorded tools before compiling project proofs or GPU artifacts.

This is the strict maintainer check: tools must be the pinned versions and tested contents. Tool paths come
from runtime/toolchain.py (environment overrides, the pins file's paths, then discovery); `kcert doctor`
is the user-facing report that accepts untested tools.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from runtime import profiles, toolchain  # noqa: E402


def command(*args):
    result = subprocess.run(list(map(str, args)), capture_output=True, text=True, check=True)
    return result.stdout + result.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pins', type=Path,
                        default=Path(os.environ.get('KCERT_TOOLCHAIN_PINS', ROOT / 'docs/toolchain_pins.json')))
    parser.add_argument('--proof-only', action='store_true')
    parser.add_argument('--native', action='store_true')
    parser.add_argument('--profile', default=os.environ.get('KCERT_PROFILE') or profiles.DEFAULT_PROFILE,
                        help='target profile whose toolkit --native checks (default: KCERT_PROFILE, else a100@v0)')
    parser.add_argument('--runner', action='store_true',
                        help='a runner host (#588): skip the proof tools, which build the compilers elsewhere')
    args = parser.parse_args()
    if args.proof_only and args.native:
        parser.error('--proof-only and --native cannot be combined')
    if args.runner and not args.native:
        parser.error('--runner requires --native')
    pins_path = args.pins.expanduser().resolve()
    pins = json.loads(pins_path.read_text())
    tools = pins['tools']
    paths = {name: str(toolchain.tool_path(name, pins)) for name in ('mlir_opt', 'llc')} if not args.proof_only else {}
    results = {}

    def check(name, actual, pattern):
        if not re.search(pattern, actual):
            raise ValueError(f'{name} differs from the recorded version: {actual.strip()}')
        results[name] = actual.strip()

    if args.runner:
        results['proof_tools'] = 'not checked: runner host'
    else:
        check('rocq', command('rocq', '-v'), r'version ' + re.escape(tools['rocq']) + r'\b')
        check('ocaml', command('ocamlc', '-version'), r'^' + re.escape(tools['ocaml']) + r'\s*$')
        check('dune', command('dune', '--version'), r'^' + re.escape(tools['dune']) + r'\s*$')
        with tempfile.TemporaryDirectory(prefix='kdv-toolchain-') as tmp:
            probe = Path(tmp) / 'ToolchainProbe.v'
            probe.write_text('From Stdlib Require Import NArith.\n'
                             'From Flocq Require Import Version.\n'
                             'Goal Flocq_version = 40202%N. Proof. vm_compute. reflexivity. Qed.\n')
            command('rocq', 'compile', '-q', probe)
        results['flocq'] = '4.2.2 (compiled version check)'
        command('coq_makefile', '--help')
        results['coq_makefile'] = 'available'
    if not args.proof_only:
        check('mlir_opt', command(paths['mlir_opt'], '--version'),
              r'LLVM version ' + re.escape(tools['llvm_mlir']) + r'\b')
        check('llc', command(paths['llc'], '--version'),
              r'LLVM version ' + re.escape(tools['llvm_mlir']) + r'\b')
        targets = command(paths['llc'], '--version')
        if 'nvptx64' not in targets:
            raise ValueError('LLVM was built without the NVPTX target')
    if args.native:
        resolved = profiles.resolve_pins(pins, args.profile)
        ptxas = toolchain.tool_path('ptxas', resolved)
        cuobjdump = toolchain.tool_path('cuobjdump', resolved)
        check('ptxas', command(ptxas, '--version'), r'V' + re.escape(resolved['tools']['ptxas']) + r'\b')
        command(cuobjdump, '--version')
        results['tool_sha256'] = profiles.check_tool_contents(resolved, {
            'mlir_opt': toolchain.tool_path('mlir_opt', resolved), 'ptxas': ptxas, 'cuobjdump': cuobjdump})
        library = toolchain.libdevice_path(ptxas)
        expected = profiles.profile(args.profile)['toolkit']['libdevice_sha256']
        if hashlib.sha256(library.read_bytes()).hexdigest() != expected:
            raise ValueError('CUDA libdevice differs from the recorded library')
        results['profile'] = args.profile
        results['libdevice_sha256'] = expected
        results['gpu'] = command('nvidia-smi', '--query-gpu=name,driver_version', '--format=csv,noheader').strip()
        drivers = set(command('nvidia-smi', '--query-gpu=driver_version', '--format=csv,noheader').split())
        pinned = profiles.pinned_driver(pins, args.profile)
        if drivers != {pinned}:
            raise ValueError(f'the CUDA driver {sorted(drivers)} differs from the pinned {pinned}')
        results['cuda_driver'] = pinned
        import numpy
        results['numpy'] = numpy.__version__
    print(json.dumps({'pins': str(pins_path), 'checks': results}, indent=2))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f'Toolchain check failed: {error}', file=sys.stderr)
        if isinstance(error, subprocess.CalledProcessError):
            print((error.stdout or '') + (error.stderr or ''), file=sys.stderr)
        sys.exit(1)
