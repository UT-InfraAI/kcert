"""Build a private native diagnostic for the finite AWQ candidate checks.

This extracts the existing checked constructors and reads the retained actual
normalized JSON through the ordinary data parser. No literal source AST is
extracted. This executable is not a public transformation or emission route.
"""
import argparse
from pathlib import Path
import shlex
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    source = (ROOT / 'src/extract/Export.v').read_text()
    marker = 'Extraction "src/extract/kcert_core.ml"'
    imports = ('From Kcert.Core Require Import IndependentCarrySourceSite IndependentCarryCandidate IndependentCarryTailObserver IndependentCarryRuntimeNames IndependentCarryReductionEntry.\n'
               'From Kcert.Analyses Require Import IndependentCarryRewrite.\n\n')
    source = source.replace(marker, imports + marker)
    source = source.replace('"src/extract/kcert_core.ml"', '"' + str(output / 'kcert_core.ml') + '"')
    source = source.rstrip().removesuffix('.') + ('\n certify_independent_carry_source carry_source '
        'certify_independent_candidate_front certify_independent_carry_candidate certify_independent_tail_observer certify_independent_runtime_names certify_independent_reduction_entry.\n')
    check = output / 'CandidateNativeExtraction.v'
    check.write_text(source)
    compiler = ["rocq", "compile", *shlex.split((ROOT / "_CoqProject").read_text())]
    subprocess.run(compiler + [str(check)], cwd=ROOT, check=True)
    for suffix in ('mli', 'ml'):
        subprocess.run(['ocamlopt', '-I', str(output), '-c', str(output / ('kcert_core.' + suffix))], cwd=output, check=True)
    prefix = (ROOT / 'src/extract/public/public_source.ml').read_text().split('type numerical_binding =', 1)[0]
    driver = prefix + '\n' + (ROOT / 'test/local/independent_carry_candidate_native.ml.in').read_text()
    (output / 'candidate_check.ml').write_text(driver)
    subprocess.run(['ocamlopt', '-I', str(output), '-o', str(output / 'candidate_check'),
                    str(output / 'kcert_core.cmx'), str(output / 'candidate_check.ml')], cwd=output, check=True)
    print(output / 'candidate_check', flush=True)


if __name__ == '__main__':
    main()
