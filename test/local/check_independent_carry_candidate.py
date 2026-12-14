"""Check unified source/candidate admission against the actual AWQ source.

The caller here witnesses that source intake has a nonempty domain. This check
does not claim complete execution refinement or registered-chain performance.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.quant.torque_awq.suite import Shape


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--k', type=int, default=1152)
    parser.add_argument('--columns', type=int, default=7)
    parser.add_argument('--reuse-source-check', action='store_true')
    parser.add_argument('--generate-only', action='store_true')
    args = parser.parse_args()
    shape = Shape(args.k, args.columns)
    output = args.output.resolve()
    command = [sys.executable, str(ROOT / 'test/local/check_independent_carry_proposal.py'),
               '--output', str(output), '--k', str(args.k), '--columns', str(args.columns)]
    if args.reuse_source_check:
        command += ['--reuse-source-check', '--generate-only']
    subprocess.run(command, cwd=ROOT, check=True)
    values = []
    entries = []
    for identity, size in enumerate(shape.sizes):
        width = 32 if identity < 2 else 16
        view = f'(candidate_witness_view {identity}%nat Store{width} {size // (width // 8)}%Z)'
        constructor = 'MemrefBinding' if identity < 2 else 'FloatingMemrefBinding Binary16'
        values.append(f'{constructor} {view}')
        entries.append(f'candidate_witness_entry {identity}%nat {size}%Z {str(identity < 4).lower()}')
    text = (ROOT / 'test/ir/IndependentCarryCandidateActual.v.in').read_text()
    replacements = {'VALUES': '[' + ';'.join(values) + ']',
                    'ENTRIES': '[' + ';'.join(entries) + ']', 'COLUMNS': str(shape.columns)}
    for key, value in replacements.items():
        text = text.replace('@' + key + '@', value)
    assert not re.search(r'@[A-Z_]+@', text)
    check = output / 'IndependentCarryCandidateActual.v'
    check.write_text(text)
    if args.generate_only:
        return
    mappings = [('src/spec', 'Spec'), ('src/analyses', 'Analyses'), ('src/core', 'Core'),
                ('src/forms', 'Forms'), ('src/emit', 'Emit'),
                ('src/policies', 'Policies')]
    compiler = ['rocq', 'compile']
    for path, logical in mappings:
        compiler += ['-Q', str(ROOT / path), 'Kcert.' + logical]
    subprocess.run(compiler + ['-Q', str(output), '', str(check)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
