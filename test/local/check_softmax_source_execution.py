"""Decode the original KernelBench MLIR and check the exact bodies used by the proofs."""
from pathlib import Path
import shlex
import subprocess
import tempfile

from check_independent_carry_proposal import ROOT, normalized_module, sequence
from bench.kernelbench.l1.norm.softmax.online import workload
from kcert._mlir_parser import normalize_source

PRELUDE = """
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps Syntax FloatingValue FloatingConversions NormalizedFloating
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Analyses.halfdot Require Import ParallelHalfDotRewrite.
From Kcert.Policies.kernelbench_softmax.online Require Import SourceNormalize SourceCombine SourcePartial SourceLaunchAccuracy.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
"""


def main():
    bodies = {'partial': 'partial_body', 'normalize': 'normalize_body', 'rowmax_a': 'combine_body MaxColumns',
              'rowmax_b': 'combine_body MaxRow', 'sum_a': 'combine_body SumColumns',
              'sum_b': 'combine_body InvertRow'}
    checks = []
    assert tuple(workload.STAGES) == ('partial', 'rowmax_a', 'rowmax_b', 'sum_a', 'sum_b', 'normalize')
    for name, source in zip(workload.STAGES, workload.sources(*workload.ORIGINAL), strict=True):
        normalized, _ = normalize_source(source)
        assert normalized['declarations'] == {'gpu.kernel': {'kind': 'unit'}}
        module = 'Check_' + name
        checks.append(normalized_module(module, normalized) + f"""
Example decoded_source_body :
  option_map (fun f => decoded_body (decoded_function_region f)) (decode_normalized_function Index64 src) =
  Some ({bodies[name]}).
Proof. vm_compute. reflexivity. Qed.
Example decoded_parameter_ids :
  option_map (fun f => map fst (decoded_function_parameters f)) (decode_normalized_function Index64 src) =
  Some (seq 0 {len(normalized['parameters'])}).
Proof. vm_compute. reflexivity. Qed.
End {module}.
""")
    sizes = workload.allocation_sizes(*workload.ORIGINAL)
    caller = sequence([f'buffer {i} {size // 4}%Z' for i, size in enumerate(sizes)]
                      + ['index_arg rows', f'index_arg (rows*{workload.WIDTH})'])
    projections = sequence(sequence(f'PipelineArgument {i}' for i in binding) for binding in workload.BINDINGS)
    checks.append(f"""
Example shared_caller_bindings : forall rows,
  map (fun binding => bind_pipeline_arguments binding {caller}) {projections} =
  map (fun stage => Some (snd stage)) (softmax_stages rows).
Proof. reflexivity. Qed.
""")
    with tempfile.TemporaryDirectory() as scratch:
        proof = Path(scratch) / 'SoftmaxActualSource.v'
        proof.write_text(PRELUDE + ''.join(checks))
        subprocess.run(['rocq', 'compile', *shlex.split((ROOT / '_CoqProject').read_text()),
                        str(proof)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
