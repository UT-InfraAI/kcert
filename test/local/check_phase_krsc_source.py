"""Check the planar certificates and the source index maps of the shipped volumetric gathers."""
from pathlib import Path
import shlex
import subprocess
import tempfile

from check_independent_carry_proposal import ROOT, normalized_module, sequence
from bench.kernelbench.l2.l2_91.workload import geometry as geometry91
from bench.kernelbench.l2.common.wgmma_phase import weight_stages
from bench.kernelbench.l2.l2_phase_gelu.workload import geometry as geometry36
from kcert._mlir_parser import normalize_source


PRELUDE = """
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps Syntax FloatingValue NormalizedFloating NormalizedTypes
  NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.halfdot Require Import ParallelHalfDotRewrite.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherContract.
From Kcert.Numerics.output Require Import WgmmaPhasePremiseRange.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
"""

# (height taps, width taps, height residue, width residue) in phase order.
PHASES36 = [(1, 1, 1, 1), (1, 2, 1, 0), (2, 1, 0, 1), (2, 2, 0, 0)]
PHASES91 = [(2, 2, 1, 1), (2, 2, 1, 0), (2, 2, 0, 1), (2, 2, 0, 0)]


def schema(contract):
    assert contract['schema'] == 'kcert.source-contract/v1' and contract['scalars'] == []
    buffers = []
    for buffer in contract['buffers']:
        initialized = []
        for item in buffer['initialized']:
            assert item['start'][0] == 'view_offset' and item['length'][0] == 'constant'
            initialized.append(f"{{|initialized_start:=ContractViewOffset {item['start'][1]}%nat;"
                               f"initialized_length:=ContractConstant {item['length'][1]}|}}")
        buffers.append(f"{{|buffer_argument:={buffer['argument']}%nat;buffer_alignment:={buffer['alignment']};"
                       f"buffer_readable:={str(buffer['readable']).lower()};"
                       f"buffer_writable:={str(buffer['writable']).lower()};buffer_initialized:={sequence(initialized)}|}}")
    pairs = sequence(f'({i}%nat,{j}%nat)' for i, j in contract['separations'])
    return f'{{|contract_scalars:=[];contract_buffers:={sequence(buffers)};contract_separations:={pairs}|}}'


def example(name, source, contract, kernel, group, phases, accepted):
    normalized, _ = normalize_source(source)
    assert normalized['declarations'] == {'gpu.kernel': {'kind': 'unit'}}
    params = normalized['parameters']
    assert len(params) == 1 + len(group)
    members = []
    for (output, _), phase in zip(params[1:], group):
        th, tw, rh, rw = phases[phase]
        members.append(f'({output}%nat,Build_pg_phase {th} {tw} {rh} {rw})')
    return normalized_module(name, normalized) + f"""
Example recognized : option_map (fun f => pg_stage_check (decoded_function_parameters f) {schema(contract)}
  (Build_pg_geometry 64 128 {kernel} {kernel}) {params[0][0]}%nat {sequence(members)}
  (decoded_body (decoded_function_region f))) (decode_normalized_function Index64 src) = Some {str(accepted).lower()}.
Proof. vm_compute. reflexivity. Qed.
End {name}.
"""


def cases():
    for problem, geometry, kernel, phases, groups in (
            (36, geometry36(36), 3, PHASES36, [[0], [1, 2], [3]]),
            (91, geometry91(), 4, PHASES91, [[0, 1, 2, 3]])):
        stages = weight_stages(geometry)
        assert len(stages) == len(groups)
        for stage, group in zip(stages, groups):
            assert stage.bindings == ['w', *(f'w{j}' for j in group)]
            assert [step[0] for step in stage.steps] == ['loop.parallelize']
            name = f'P{problem}Group' + ''.join(map(str, group))
            args = stage.contract, kernel, group, phases
            yield example(name, stage.source, *args, True)
            if problem == 36 and group == [1, 2]:
                # These mutations still decode. Equal word counts alone cannot
                # distinguish the two orientations or detect a duplicate store.
                yield example('SwappedPhases', stage.source, stage.contract, kernel, group[::-1], phases, False)
                for label, old, new in (
                        ('UnflippedTap', b'%jh_next2, %one', b'%jh2, %one'),
                        ('DuplicateStore', b'memref.store %rr2, %w2[', b'memref.store %rr2, %w1['),
                        ('WrongRounding', b'constant 4096 : i32', b'constant 4095 : i32')):
                    assert stage.source.count(old) == 1
                    yield example(label, stage.source.replace(old, new), *args, False)


def indexed_example(name, stage, rounded, indices):
    """Reduce the actual decoded recipe once, then prove its index for arbitrary i."""
    normalized, _ = normalize_source(stage.source)
    source = normalized_module(name, normalized) + """
Definition recipe := Eval vm_compute in
  match decode_normalized_function Index64 src with
  | Some f=>pgx_source_recipe (decoded_function_parameters f) (decoded_body (decoded_function_region f))
  | None=>None end.
"""
    params = normalized['parameters']
    for j, index in enumerate(indices):
        # The same geometry and expression are the arguments of pg_transform and
        # pg_source_index in phase_krsc_contract_words. Check both bindings too.
        source += f"""
Definition access{j} := Eval vm_compute in
  match recipe with
  | Some (g,input,group)=>match nth_error group {j} with
    | Some (output,p)=>Some (input,output,pg_rounded g,pg_address_expr g p)
    | None=>None end
  | None=>None end.
Example words{j} : forall i:Z,
  option_map (fun '(input,output,r,e)=>(input,output,r,pg_eval i e)) access{j} =
  Some ({params[0][0]}%nat,{params[j+1][0]}%nat,{str(rounded).lower()},{index}).
Proof.
  intro i;cbn [access{j} option_map pg_eval];
    repeat match goal with
    | |- context[(((?q + 1) * ?k) mod ?t)] =>
      let rev := fresh in assert (rev: ((q+1)*k) mod t = t-1-q)
        by (apply (pg_reverse t q);apply Z.mod_pos_bound;lia);rewrite rev;clear rev
    end;repeat first [reflexivity | ring | progress f_equal].
Qed.
"""
    return source + f'End {name}.\n'


def volume_cases():
    from bench.kernelbench.l2.l2_61_77 import wgmma3d, workload

    g = workload.geometry(77)
    c = wgmma3d.CHANNELS
    for half in range(wgmma3d.SLICES):
        channel = f'(i mod {c} + {half * c})'
        yield indexed_example(f'Slice{half}', wgmma3d.slice_stage(g, half), False,
                              [f'(i / {c}) * {g.ic} + {channel}'])
        tap = f'(i / {c} mod {g.taps})'
        oc = f'(i / {c} / {g.taps})'
        yield indexed_example(f'Weight{half}', wgmma3d.weight_stage(g, half), True,
                              [f'({channel} * {g.oc} + {oc}) * {g.taps} + ({g.taps} - 1 - {tap})'])


def main():
    with tempfile.TemporaryDirectory() as directory:
        check = Path(directory) / 'PhaseGatherActual.v'
        check.write_text(PRELUDE + ''.join(cases()) + ''.join(volume_cases()))
        subprocess.run(['rocq', 'compile', *shlex.split((ROOT / '_CoqProject').read_text()),
                        str(check)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
