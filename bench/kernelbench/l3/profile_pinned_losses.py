"""Screen existing checked L3 schedules on the inputs of selected upstream operators."""

import argparse
from contextlib import ExitStack
import json
from pathlib import Path

import torch
from torch.utils._python_dispatch import TorchDispatchMode

import beam
import engine
import lower
import plans
import runner as R
from bench.kernelbench.l2.common.resident import measure
from runtime.file_digest import file_sha256


def remap(ex, row):
    archived = row.get('archived_stage', row.get('stage'))
    matches = [
        stage for stage, node in enumerate(ex.nodes)
        if node['op'] == row['op'] and node.get('module', '') == row['module']
    ]
    if row['model'] == 43:
        if row['op'] == 'aten.bmm.default':
            matches = [
                stage for stage in matches
                if ex.values[tensor_args(ex.nodes[stage])[0]]['shape'][-1] ==
                ex.values[tensor_args(ex.nodes[stage])[0]]['shape'][-2]
            ]
        elif matches:
            matches = [matches[0]]
    if len(matches) != 1:
        raise ValueError(f"cannot remap grouped stage {row['model']}/{archived}: {matches}")
    return matches[0]


def tensor_args(node):
    return [arg['tensor'] for arg in node['args'] if isinstance(arg, dict) and 'tensor' in arg]


class FunctionalCapture(TorchDispatchMode):
    def __init__(self, ex, targets, seen):
        self.ex = ex
        self.targets = targets
        self.seen = seen

    def __torch_dispatch__(self, op, types, args=(), kwargs=None):
        for stage, node in self.targets.items():
            if str(op) != node['op']:
                continue
            names = tensor_args(node)
            targets = [self.ex.view(name) for name in names]
            if len(args) >= len(targets) and all(
                isinstance(src, torch.Tensor) and src.shape == target.shape
                for src, target in zip(args, targets)
            ):
                if stage in self.seen:
                    raise ValueError(f"ambiguous functional operand capture at stage {stage}")
                for src, target in zip(args, targets):
                    target.copy_(src)
                self.seen.add(stage)
        return op(*args, **(kwargs or {}))


def capture_inputs(ex, selected):
    stages = {stage: ex.nodes[stage] for stage in selected}
    functional = {}
    seen = set()

    def hook(stage, node):
        names = tensor_args(node)
        name = names[1 if node['op'] == 'aten.addmm.default' else 0]

        def copy_input(_, args):
            if stage in seen:
                raise ValueError(f"ambiguous module input capture at stage {stage}")
            dst = ex.view(name)
            dst.copy_(args[0].reshape(dst.shape))
            seen.add(stage)

        return copy_input

    with R.gpu_phase('capture pinned operands'), torch.no_grad(), beam.fp32_eager(torch), ExitStack() as stack:
        for stage, node in stages.items():
            if node.get('module'):
                handle = ex.model.get_submodule(node['module']).register_forward_pre_hook(hook(stage, node))
                stack.callback(handle.remove)
            else:
                functional[stage] = node
        if functional:
            stack.enter_context(FunctionalCapture(ex, functional, seen))
        ex.model(*ex.inputs)
        torch.cuda.synchronize()
    if seen != set(stages):
        raise ValueError(f"missing captured inputs at stages {sorted(set(stages) - seen)}")


def strict_reference(ex, group):
    start, count = group['first'], group['count']
    stages = list(range(start, start + count))
    candidates = {}
    for stage in stages:
        info = ex.infos[stage]
        default = plans.baseline(info)
        ordered = [p for p in plans.plan_moves(info, default, tf32=False) if plans.numerics(p) == 'ordered']
        for plan in [default, *ordered]:
            item = {'first': stage, 'count': 1, 'plan': plan}
            try:
                candidates.setdefault(stage, []).append(ex.group_lowering(item))
            except (ValueError, lower.Unsupported):
                continue

    def prepare(stage):
        for kernels, workspaces in candidates.get(stage, []):
            compiled = ex.compile_all(kernels)
            if all(not isinstance(value, str) for value in compiled.values()):
                return kernels, workspaces
        raise ValueError(f"no admitted ordered reference for stage {stage}")

    lowered = [prepare(stage) for stage in stages]
    with R.gpu_phase('strict anchor reference'):
        for stage, (kernels, workspaces) in zip(stages, lowered):
            loaded = ex.load_all(kernels)
            if any(isinstance(value, str) for value in loaded.values()):
                raise RuntimeError(f"ordered reference load failed at stage {stage}: {loaded}")
            ex.allocate_workspaces(workspaces)
            ex.launcher(kernels)()
            ex.references[stage] = ex.region(ex.infos[stage]['out'], ex.out_elements(stage)).clone()
        if ex.nodes[start]['op'] in engine.PINNED_TF32_OPS:
            ex.pinned_error[start] = ex.pinned_stage_error(start)


CURRENT_ARCHIVES = {
    (9, 'tf32'): 'm0-beam-tf32',
    (15, 'strict'): 'strict-opt',
    (16, 'tf32'): 'sweep-integ-next',
    (22, 'tf32'): 'm0-beam-tf32',
    (23, 'tf32'): 'm0-beam-tf32',
    (27, 'strict'): 'strict-opt',
    (27, 'tf32'): 'sweep-integ-next',
    (28, 'tf32'): 'netvlad',
    (32, 'tf32'): 'netvlad',
    (43, 'tf32'): 'softmax-row-v2',
}


def current_archive(archives, row):
    directory = CURRENT_ARCHIVES[row['model'], row['track']]
    part = Path(f"{row['model']:02d}") / 'beam.json'
    path = archives / directory / part
    if directory == 'm0-beam-tf32' and not path.is_file():
        donor = archives.parents[1] / '.claude/worktrees/fusion-m0/outputs/l3-autotune'
        path = donor / directory / str(row['model']) / 'beam.json'
    return path


def base_groups(ex, row, stage, archives):
    archival = {'first': stage, 'count': 1, 'plan': row['plan']}
    archive = current_archive(archives, row)
    config = json.loads(archive.read_text())['tracks'][row['track']]['config']
    end = config[-1]['first'] + config[-1]['count']
    source_stage = stage if end == len(ex.nodes) else row.get('archived_stage', row.get('stage'))
    saved = next(group for group in config if group['first'] == source_stage)
    # The old #43 softmax timing covered its stats stage. Check the complete current one-pass operator.
    count = 2 if row['model'] == 43 and row['op'] == 'aten._softmax.default' else 1
    if saved['count'] != count:
        raise ValueError(f"current archive has a different group span for {row['model']}/{source_stage}")
    current = dict(saved, first=stage)
    return (current if count == 2 else archival), current, archive


def strict_donor(row, stage, archives):
    if row['track'] != 'tf32' or row['model'] not in (16, 27):
        return None
    path = archives / 'strict-opt' / f"{row['model']:02d}" / 'beam.json'
    config = json.loads(path.read_text())['tracks']['strict']['config']
    return next(group for group in config if group['first'] == stage and group['count'] == 1)


def initial_moves(info, plan, tf32):
    moves = plans.plan_moves(info, plan, tf32=tf32)
    if info['family'] == 'gemm':
        result = list(moves)
        for entry in moves:
            kind = entry['kind']
            if kind in ('gemm_padded', 'gemm_tiles', 'gemm_splitk_t'):
                result.extend(
                    pick for pick in plans.plan_moves(info, entry, tf32=tf32)
                    if pick['kind'] == kind
                )
        return result
    return moves


def groups_unique(groups):
    return list({engine.group_key(group): group for group in groups}.values())


def device_recheck(ex, row, groups, repetitions):
    stage = groups[0]['first']
    lowered = [(group, ex.group_lowering(group)) for group in groups]
    node = ex.nodes[stage]

    def eager():
        with torch.no_grad(), beam.tf32_flags(torch, row['track'] == 'tf32', row['track'] == 'tf32'):
            return R.eager_stage(torch, node, ex.values, ex.view)

    with R.gpu_phase('pinned paired stage confirmation'):
        operations = {'torch': eager}
        launches = {}
        for group, (kernels, workspaces) in lowered:
            key = engine.group_key(group)
            ex.allocate_workspaces(workspaces)
            operations[key] = ex.launcher(kernels)
            launches[key] = []
            for kernel in kernels:
                artifact = ex.builds[kernel.key()]
                fields = ('entry_point', 'grid_dim', 'block_dim', 'dynamic_smem_bytes', 'argument_abi')
                binding = {field: artifact.binding[field] for field in fields}
                launches[key].append({'kernel_key': kernel.key(), 'binding': binding,
                                      'resources': artifact.resources})
        with ex.preserved(groups):
            graphs = {}
            for key, run in operations.items():
                stream = torch.cuda.Stream()
                stream.wait_stream(torch.cuda.current_stream())
                with torch.cuda.stream(stream):
                    run()
                stream.synchronize()
                graph = torch.cuda.CUDAGraph()
                with torch.cuda.graph(graph, stream=stream):
                    run()
                graphs[key] = graph
            timing = measure(torch, {key: graph.replay for key, graph in graphs.items()}, list(graphs),
                             warmups=2, repetitions=repetitions, rounds=3, seed=ex.problem)
        rechecks = {
            engine.group_key(group): ex.check_group(group, graphs[engine.group_key(group)].replay)
            for group in groups
        }
        guards = [
            name for name, raw in ex.raw.items()
            if not (bool(torch.all(raw[:R.GUARD] == R.POISON)) and bool(torch.all(raw[-R.GUARD:] == R.POISON)))
        ]
    return {'timing': timing, 'checks': rechecks, 'launches': launches, 'bad_guards': guards}


def screen(ex, row, stage, archives, repetitions):
    original, current, archive = base_groups(ex, row, stage, archives)
    reference = dict(current)
    strict_reference(ex, reference)
    info = ex.group_info(current)
    tf32 = row['track'] == 'tf32'
    moves = [dict(current, plan=plan) for plan in initial_moves(info, current['plan'], tf32)]
    donor = strict_donor(row, stage, archives)
    candidates = groups_unique([original, current, *([donor] if donor else []), *moves])
    search = beam.Search(ex, {})
    search.evaluate([[group] for group in candidates])
    key = engine.group_key
    usable = [group for group in candidates if search.checks[key(group)]['passed']]
    if not usable:
        raise RuntimeError(f"all checked candidates failed at stage {stage}: {search.checks}")
    winner = min(usable, key=lambda group: search.cost[key(group)])
    if winner['plan']['kind'] == 'gemm_folds':
        extra = [dict(current, plan={'kind': 'gemm_folds', 'block': block}) for block in (32, 64)]
        if info.get('a_pitch'):
            extra += [dict(current, plan=dict(group['plan'], pack_a=True)) for group in candidates
                      if group['plan']['kind'] == 'gemm_tiles']
    else:
        entry = winner['plan']['kind']
        extra = [dict(winner, plan=plan) for plan in plans.plan_moves(info, winner['plan'], tf32=tf32)
                 if plan['kind'] == entry]
    extra = [group for group in groups_unique(extra) if key(group) not in search.checks]
    if extra:
        search.evaluate([[winner], *[[group] for group in extra]])
        candidates += extra
        usable = [group for group in candidates if search.checks[key(group)]['passed']]
        winner = min(usable, key=lambda group: search.cost[key(group)])

    finalists = groups_unique(
        [group for group in (original, current, donor, winner)
         if group is not None and search.checks[key(group)]['passed']]
    )
    confirmation = device_recheck(ex, row, finalists, repetitions)
    timings = confirmation['timing']['summary']
    passing = [
        group for group in finalists
        if confirmation['checks'][key(group)]['passed'] and not confirmation['bad_guards']
    ]
    if not passing:
        raise RuntimeError(f"no finalist passed paired graph recheck at stage {stage}")
    best = min(passing, key=lambda group: timings[key(group)]['median'])
    with R.gpu_phase('evict pinned workspaces'):
        ex.evict_workspaces([])
    return {'current_stage': stage, 'archived_group': original, 'current_group': current,
            'current_archive': str(archive), 'strict_donor': donor,
            'best_group': best, 'candidates': candidates, 'screen_checks': search.checks,
            'screen_ms': search.cost, 'confirmation': confirmation}


def confirm_model(ex, report, archives, output, repetitions):
    rows = [row for row in report['rows'] if 'confirmation' in row]
    payload = {'model': ex.problem, 'compiler_sha256': file_sha256(R.EXECUTABLE), 'tracks': {}}
    # Compare the exact current whole-model config and the same config with passing stage winners.
    for track in sorted({row['pin']['track'] for row in rows}):
        changes = [row for row in rows if row['pin']['track'] == track]
        path = current_archive(archives, changes[0]['pin'])
        current = json.loads(path.read_text())['tracks'][track]['config']
        position = 0
        for group in current:
            if group['first'] != position:
                raise ValueError(f"invalid plan spans in {path}")
            position += group['count']
        if position != len(ex.nodes):
            raise ValueError(f"{path} covers {position} stages, current source has {len(ex.nodes)}")
        selected = {row['current_stage']: row['best_group'] for row in changes}
        if not selected.keys() <= {group['first'] for group in current}:
            raise ValueError(f"stage winners are missing from {path}")
        candidate = []
        for group in current:
            winner = selected.get(group['first'], group)
            if winner['count'] != group['count']:
                raise ValueError(f"candidate changes the span at stage {group['first']}")
            candidate.append(winner)
        if current == candidate:
            print(ex.problem, track, 'current model already uses the stage winners', flush=True)
            continue
        result = {'model': ex.problem, 'track': track, 'compiler_sha256': file_sha256(R.EXECUTABLE),
                  'current_archive': str(path), 'changed_stages': [g['first'] for g, h in zip(current, candidate)
                                                                  if g != h]}
        for name, config in [('current', current), ('candidate', candidate)]:
            confirmation = beam.confirm(torch, ex, config, (1907, 1234), repetitions, track,
                                        phased_references=True)
            result[name] = {'config': config, 'model_gate': beam.model_gate(confirmation, track),
                            'tier': beam.model_tier(confirmation, track), 'confirmation': confirmation}
            payload['tracks'][track] = result
            output.write_text(json.dumps(payload, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--problem', type=int, required=True)
    parser.add_argument('--pins', type=Path, required=True)
    parser.add_argument('--workspace', type=Path, required=True, help='root of pinned model inputs and L3 archives')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--confirm-from', type=Path, help='confirm current and winning schedules as whole models')
    parser.add_argument('--stages', nargs='+', type=int, help='filter by remapped stage number')
    parser.add_argument('--seed', type=int, default=1907)
    parser.add_argument('--jobs', type=int, default=6)
    parser.add_argument('--repetitions', type=int, default=12)
    args = parser.parse_args()
    if min(args.jobs, args.repetitions) < 1:
        parser.error('--jobs and --repetitions must be positive')
    if not R.ADMISSION:
        parser.error("use the narrow GPU launcher with admission enabled")
    R.CONSTRUCTIONS = args.workspace / 'outputs/l3-source-constructions'
    R.GRAPHS = args.workspace / 'outputs/l3-cpu-start/graphs'
    R.UPSTREAM = args.workspace / 'outputs/l3-cpu-start/upstream/level3'
    pins = json.loads(args.pins.read_text())
    rows = [row for row in pins['rows'] if row['model'] == args.problem]
    if not rows:
        parser.error('problem has no pinned stages')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    ex = engine.Executor(torch, args.problem, seed=args.seed, jobs=args.jobs)
    if args.confirm_from:
        saved = json.loads(args.confirm_from.read_text())
        if saved['model'] != args.problem or saved['compiler_sha256'] != file_sha256(R.EXECUTABLE):
            raise ValueError('the stage screen must use this model and compiler')
        confirm_model(ex, saved, args.workspace / 'outputs/l3-autotune', args.output, args.repetitions)
        return
    ex.references = [None] * len(ex.nodes)
    ex.before, ex.pinned_error, ex.torch_not_tf32 = {}, {}, {}
    output = {'model': args.problem, 'seed': args.seed, 'compiler_sha256': file_sha256(R.EXECUTABLE), 'rows': []}
    selected = {remap(ex, row): row for row in rows}
    if len(selected) != len(rows):
        raise ValueError("multiple pins resolved to the same stage")
    if args.stages is not None:
        if not set(args.stages) <= selected.keys():
            parser.error('requested stage is not a pin for this model')
        selected = {stage: selected[stage] for stage in args.stages}
    for stage, row in selected.items():
        try:
            capture_inputs(ex, [stage])
            result = screen(ex, row, stage, args.workspace / 'outputs/l3-autotune', args.repetitions)
        except (ValueError, RuntimeError, AssertionError) as error:
            result = {'current_stage': stage, 'error': str(error)}
        output['rows'].append({'pin': row, **result})
        args.output.write_text(json.dumps(output, indent=2) + '\n')
        if 'error' in result:
            print(args.problem, stage, result['error'], flush=True)
        else:
            medians = result['confirmation']['timing']['summary']
            print(args.problem, stage, result['best_group']['plan'],
                  medians[engine.group_key(result['best_group'])]['median'], medians['torch']['median'], flush=True)


if __name__ == '__main__':
    main()
