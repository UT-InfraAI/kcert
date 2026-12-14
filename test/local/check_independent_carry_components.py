"""Check every actual AWQ full and tail component against the proposed worker.

This is source-component and entry proof progress, not a registered pass or a
performance measurement. The retained proposal checker binds the fixture to
the actual normalized source before this additional Rocq check runs.
"""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--k', type=int, default=1152)
    parser.add_argument('--columns', type=int, default=7)
    parser.add_argument('--reuse-source-check', action='store_true')
    args = parser.parse_args()
    output = args.output.resolve()
    command = [sys.executable, str(ROOT / 'test/local/check_independent_carry_proposal.py'),
               '--output', str(output), '--k', str(args.k), '--columns', str(args.columns)]
    if args.reuse_source_check:
        command.append('--reuse-source-check')
    subprocess.run(command, cwd=ROOT, check=True)
    check = output / 'IndependentCarryComponentsActual.v'
    check.write_text((ROOT / 'test/ir/IndependentCarryComponentsActual.v.in').read_text())
    mappings = [('src/spec', 'Spec'), ('src/analyses', 'Analyses'), ('src/core', 'Core'),
                ('src/forms', 'Forms'), ('src/emit', 'Emit'),
                ('src/policies', 'Policies')]
    compiler = ['rocq', 'compile']
    for path, logical in mappings:
        compiler += ['-Q', str(ROOT / path), 'Kcert.' + logical]
    subprocess.run(compiler + ['-Q', str(output), '', str(check)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
