#!/usr/bin/env python3
"""Build and confirm a wide convolution and its optional epilogue on both GH200 tracks.

Build with the worktree's native source_core and pinned h100@v0 tools.
The build directory is portable between the build host and the GPU host.
"""
import argparse
import json
import math
import os
from pathlib import Path
import statistics
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def build(args):
    if args.device:
        os.environ['KCERT_BENCH_DEVICE'] = args.device
    from bench.common import target
    from bench.export.l1 import apply_stage_hints, export_l1_kernel
    from kcert.launch import CompiledPipeline
    from runtime.launch.tensor_map import described_maps
    import family_conv as conv

    if os.environ.get('KCERT_PROFILE') != 'h100@v0':
        raise ValueError('build requires KCERT_PROFILE=h100@v0')
    shape = conv.Geometry(args.batch, args.ic, args.oc, tuple(args.spatial), (3, 3),
                          tuple(args.stride), (1, 1), (1, 1), 1, args.bias)
    info = {'family': 'conv', **shape.notes(), 'a': ('x', 0), 'b': ('w', 0),
            'bias': ('bias', 0), 'out': ('y', 0), 'out_elements': shape.outputs}
    args.directory.mkdir(exist_ok=True, parents=True)
    recipe = {'geometry': shape.notes(), 'relu': args.relu, 'tracks': {}}
    tf32 = {'kind': 'conv_wgmma', 'variant': conv.wgmma_conv_variants(shape)[0], 'grid': 264, 'block': 256}
    if args.oc_tile is not None:
        tf32['oc_tile'] = args.oc_tile
        if args.oc_tile == 256:
            tf32['variant'] = 'conv'
    used = set()
    for track, plan in [('strict', conv.baseline(info)), ('tf32', tf32)]:
        kernels, workspace = conv.kernels(info, plan, ['relu'] if args.relu else [], info['out'])
        bindings = []
        for kernel in kernels:
            name = kernel.family + '-' + kernel.key()
            bindings.append([name, kernel.arguments])
            if name in used:
                continue
            used.add(name)
            program = export_l1_kernel(kernel.source, kernel.contract, steps=kernel.steps, policy=kernel.policy)
            session = program.open_session(target='h100@v0', device=target.TARGET_DEVICE, executable=args.core)
            directory = args.directory / name
            apply_stage_hints(session, program).build(directory)
            manifest = directory / 'manifest.json'
            details = json.loads(manifest.read_text())
            for stage in details['stages']:
                if stage.get('tensor_maps'):
                    described_maps({**stage, 'entry_point': stage['symbol']})
                artifact = directory / Path(stage['artifact']).name
                emitted = artifact.read_bytes()
                if any(token not in emitted for token in kernel.emission_requires):
                    raise RuntimeError(f'{name} failed its native emission guard')
                stage['artifact'] = artifact.name
            save(manifest, details)
            CompiledPipeline.from_build(directory)
        recipe['tracks'][track] = {'plan': plan, 'kernels': bindings, 'workspace': workspace}
    save(args.directory / 'fixture.json', recipe)


def graph_ms(torch, fn):
    side = torch.cuda.Stream()
    side.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(side):
        for _ in range(4):
            result = fn()
    torch.cuda.current_stream().wait_stream(side)
    graph = torch.cuda.CUDAGraph()
    with torch.cuda.graph(graph, stream=side):
        result = fn()
    graph.replay()
    pairs = []
    for _ in range(9):
        begin = torch.cuda.Event(enable_timing=True)
        end = torch.cuda.Event(enable_timing=True)
        begin.record()
        for _ in range(16):
            graph.replay()
        end.record()
        pairs.append((begin, end))
    torch.cuda.synchronize()
    return statistics.median(a.elapsed_time(b) / 16 for a, b in pairs)


def run(args):
    import torch
    from kcert.launch import CompiledPipeline

    recipe = json.loads((args.directory / 'fixture.json').read_text())
    geom = recipe['geometry']
    n, ic, oc = geom['batch'], geom['ic'], geom['oc']
    h, w = geom['spatial']
    stride = tuple(geom['stride'])
    sizes = dict(x=n*ic*h*w, w=oc*ic*9, bias=oc, y=n*oc*math.ceil(h/stride[0])*math.ceil(w/stride[1]))
    defaults = (torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32)

    if defaults != (True, False):
        raise RuntimeError(f'Expected Torch Default cuDNN/matmul TF32 flags (True, False), got {defaults}')

    def layer(x, weight, bias):
        result = torch.nn.functional.conv2d(x, weight, bias, stride=stride, padding=1)
        return result.relu() if recipe.get('relu', True) else result

    def one(track, flags, seed):
        torch.manual_seed(seed)
        torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32 = False, False
        actions = recipe['tracks'][track]
        sentry = -1234567.0
        raw = {name: torch.full((count + 128,), sentry, device='cuda')
               for name, count in {**sizes, **actions['workspace']}.items()}
        views = {name: storage[64:-64] for name, storage in raw.items()}
        x = views['x'].view(n, ic, h, w).normal_()
        weight = views['w'].view(oc, ic, 3, 3).normal_().div_(math.sqrt(ic * 9))
        bias = views['bias'].normal_() if geom['has_bias'] else None
        oracle = layer(x, weight, bias)
        out = views['y'].view_as(oracle).fill_(float('nan'))
        torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32 = flags
        compiled, prepared = {}, []
        for name, arguments in actions['kernels']:
            if name not in compiled:
                folder = args.directory / name
                pipe = CompiledPipeline.from_build(folder, compile_cubins=False)
                pipe.cubins = {s.stage_id: folder / 'cubins' / f'{s.stage_id}.cubin' for s in pipe.plan.stages}
                compiled[name] = pipe
            buffers = {i: views[a[1]][a[2]:] for i, a in enumerate(arguments) if a[0] == 'buffer'}
            scalars = {i: a[1] for i, a in enumerate(arguments) if a[0] == 'integer'}
            prepared.append(compiled[name].prepare(buffers, scalars))

        def launch():
            for task in prepared:
                task.launch(stream=torch.cuda.current_stream().cuda_stream)

        launch()
        torch.cuda.synchronize()
        torch._dynamo.reset()
        reference = torch.compile(layer, fullgraph=True)
        expected = reference(x, weight, bias)
        eager = layer(x, weight, bias)
        candidate_ms = graph_ms(torch, launch)
        compile_ms = graph_ms(torch, lambda: reference(x, weight, bias))
        eager_ms = graph_ms(torch, lambda: layer(x, weight, bias))
        guards = all(bool((v[:64] == sentry).all() & (v[-64:] == sentry).all()) for v in raw.values())
        finite = bool(out.isfinite().all())
        strict_ok = torch.allclose(out, oracle, atol=1e-4, rtol=1e-4)
        matched_ok = torch.allclose(out, expected, atol=1e-2, rtol=1e-2)
        eager_ok = torch.allclose(out, eager, atol=1e-2, rtol=1e-2)
        relative_l2 = ((out - expected).norm() / expected.norm().clamp_min(1e-20)).item()
        passed = guards and finite and matched_ok and eager_ok and (track != 'strict' or strict_ok)
        print(json.dumps(dict(track=track, seed=seed, geometry=geom, relu=recipe.get('relu', True), torch=torch.__version__, gpu=torch.cuda.get_device_name(),
                              cudnn_tf32=flags[0], matmul_tf32=flags[1], repeats=9, replays_per_repeat=16,
                              candidate_graph_ms=candidate_ms, torch_compile_graph_ms=compile_ms, torch_eager_graph_ms=eager_ms,
                              candidate_abs_vs_strict=(out-oracle).abs().max().item(),
                              eager_abs_vs_strict=(eager-oracle).abs().max().item(),
                              compile_abs_vs_strict=(expected-oracle).abs().max().item(),
                              matched_max_abs=(expected-out).abs().max().item(), strict_allclose_1e4=strict_ok,
                              matched_allclose_1e2=matched_ok, matched_rel_l2=relative_l2,
                              matched_eager_max_abs=(eager-out).abs().max().item(), matched_eager_allclose_1e2=eager_ok,
                              guards=guards, finite=finite, passed=passed)), flush=True)
        for pipe in compiled.values():
            pipe.close()
        return passed

    try:
        with torch.no_grad():
            results = [one(track, flags, seed) for seed in (1907, 1234)
                       for track, flags in [('strict', defaults), ('tf32', (True, True))]]
    finally:
        torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32 = defaults
    return 0 if all(results) else 1


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='action', required=True)
    prepare = commands.add_parser('build')
    prepare.add_argument('directory', type=Path)
    prepare.add_argument('--core', default=str(ROOT / 'outputs/public-native/source_core'))
    prepare.add_argument('--device', help='GH200 identifier (cuda-uuid:<32 hex digits>) for an offline build')
    prepare.add_argument('--batch', type=int, default=10)
    prepare.add_argument('--ic', type=int, default=128)
    prepare.add_argument('--oc', type=int, default=256)
    prepare.add_argument('--bias', action=argparse.BooleanOptionalAction, default=True)
    prepare.add_argument('--relu', action=argparse.BooleanOptionalAction, default=True)
    prepare.add_argument('--oc-tile', type=int, choices=(64, 128, 256), help='explicit guarded WGMMA channel tile')
    prepare.add_argument('--spatial', type=int, nargs=2, default=(56, 56))
    prepare.add_argument('--stride', type=int, nargs=2, default=(1, 1))
    measure = commands.add_parser('run')
    measure.add_argument('directory', type=Path)
    args = parser.parse_args()
    raise SystemExit(build(args) if args.action == 'build' else run(args))
