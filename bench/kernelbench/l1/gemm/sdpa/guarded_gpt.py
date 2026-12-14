"""Build and replay the archived full GPT model with per-input attention dispatch."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
from statistics import median
import time

from kcert.launch import CompiledPipeline

from .guarded import GuardedAttentionLaunch, prepared_group, root_tensor

ROOT = Path(__file__).resolve().parents[5]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save_original(model, dest, track='strict'):
    from kcert.program import parse_program_mlir
    from . import gpt_capture

    suffix = '_wgmma' if track == 'tf32' else ''
    folder = ROOT / 'bench/kernelbench/l3/kcert/h100' / f'model_{model}{suffix}_seg0'
    policies = ('a100-tf32-mma/v1', 'exact', 'tf32-rne/v1') if track == 'tf32' else ('exact',)
    prepared = gpt_capture.prepared_source(model, target='h100@v0', archive_track=track, allowed_policies=policies)
    ir, _ = parse_program_mlir(prepared.mlir())
    selected = {st['id']: st for st in ir['stages']}
    qk, eq, _, _, norm, pv = gpt_capture.STAGES[model]

    def root(stage, arg):
        buf = ir['buffers'][selected[stage]['args'][arg]['buf']]
        while buf['kind'] == 'subview':
            if buf['offset'] != 0:
                raise ValueError('the packed boundary does not start at the root base')
            buf = ir['buffers'][buf['base']]
        return buf['name']

    bindings = dict(q=root(qk, 0), k=root(qk, 1), v=root(pv, 1), out=root(pv, 2), mask=root(eq, 0))
    spec = importlib.util.spec_from_file_location('archived_gpt_schedule', folder / 'pipeline.py')
    recipe = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(recipe)
    scheduled = recipe.apply(prepared)
    receipt = scheduled.build(dest)
    manifest = json.loads(receipt.manifest_path.read_text())
    for stage in manifest['stages']:
        stage['artifact'] = Path(stage['artifact']).name
    receipt.manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')
    compiled = CompiledPipeline.from_build(dest)
    names = [s.stage_id for s in compiled.plan.stages]
    start = names.index(qk)
    stop = names.index(pv) + 1
    if names[start:stop] != [qk, f'{norm}_gathered', pv]:
        raise ValueError('the exact original attention fallback does not form a contiguous interval')
    paths = [receipt.manifest_path, *(st.artifact_path for st in compiled.plan.stages), *compiled.cubins.values()]
    info = {'model': model, 'original_track': track, 'boundary': bindings, 'start': start, 'stop': stop, 'stages': names,
            'source_sha256': {p.name: digest(p) for p in (folder/'source.mlir', folder/'contract.json', folder/'pipeline.py')},
            'sha256': {str(p.relative_to(dest.resolve())): digest(p) for p in paths}}
    (dest/'guarded-source.json').write_text(json.dumps(info, indent=2, sort_keys=True) + '\n')
    return info


def open_artifacts(original, fused):
    original_info = json.loads((original/'guarded-source.json').read_text())
    fused_info = json.loads((fused/'sdpa-cubin.json').read_text())
    if (original_info.get('original_track', 'strict') == 'tf32') != fused_info['signature'].get('archived_tf32_source', False):
        raise ValueError('the original and fused proof receipts use different archived source arithmetic')
    if original_info['model'] != fused_info['signature'].get('l3_gpt_six_stages'):
        raise ValueError('the original full model and chosen six-stage source differ')
    norm_model = fused_info['signature'].get('norm_model')
    if norm_model is not None and norm_model != original_info['model']:
        raise ValueError('the per-vector norm domain differs from this full model')
    if fused_info['signature'].get('qk_magnitude_below_power') != (2 if norm_model else 0):
        raise ValueError('the guarded GPT replay requires the widened bound of one')
    for directory, hashes in ((original, original_info['sha256']), (fused, fused_info['sha256'])):
        for relative, expected in hashes.items():
            path = directory / relative
            if directory == fused and relative.endswith('.cubin'):
                path = directory/'cubins'/relative
            if digest(path) != expected:
                raise ValueError(f'artifact hash mismatch for {path}')
    pipelines = [CompiledPipeline.from_build(p, compile_cubins=False) for p in (original, fused)]
    stage, = pipelines[1].plan.stages
    binding = stage.subgraph_binding
    expected = dict(causal=True, dim=96, length=512, pairs=1024, scale_word=0x3dd105ec, wide_inputs=True)
    if norm_model:
        expected['norm_inputs'] = True
    if original_info.get('original_track') == 'tf32':
        expected['source_tf32'] = True
    if (binding['family'] != 'attention.fused_online_sdpa' or binding['params'] != expected or
            binding['variant'] not in ('strict', 'strict_warp', 'tf32_qk', 'tf32_mma', 'tf32_mma_pruned')):
        raise ValueError('the fused receipt does not certify the captured pitched-mask geometry')
    native = binding['variant'] in ('tf32_mma', 'tf32_mma_pruned')
    if native != ('matrix_instruction' in fused_info['signature']):
        raise ValueError('the control receipt disagrees with the signed arithmetic policy')
    for pipeline, folder in zip(pipelines, (original, fused)):
        pipeline.cubins.update({st.stage_id: folder/'cubins'/f'{st.stage_id}.cubin' for st in pipeline.plan.stages})
    return pipelines[0], pipelines[1], original_info, native


def pinned_model(torch, model, seed, data):
    manifest = json.loads((ROOT/'bench/kernelbench/l3/upstream_manifest.json').read_text())
    entry = next(r for r in manifest['files'] if int(r['name'].split('_')[0]) == model)
    path = data/'upstream/level3'/entry['name']
    if digest(path) != entry['sha256']:
        raise ValueError(f'pinned KernelBench input source changed: {path}')
    spec = importlib.util.spec_from_file_location('pinned_guarded_gpt', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    graph = json.load(gzip.open(data/'graphs'/f'{model:02d}-graph.json.gz'))
    if graph['upstream_sha256'] != entry['sha256']:
        raise ValueError('the pinned input generator and capture have different hashes')
    torch.manual_seed(42)
    instance = module.Model(*module.get_init_inputs()).cuda()
    instance.train(bool(graph['training']))
    torch.manual_seed(seed)
    return instance, [x.cuda() for x in module.get_inputs()], graph


def bind_pinned(torch, pipeline, model, inputs, graph):
    bound = {}
    for value in graph['values'].values():
        kind, _, key = (value.get('label') or '').partition(':')
        if kind == 'input':
            word = inputs[int(key)]
        elif kind == 'parameter':
            word = model.get_parameter(key)
        elif kind == 'buffer':
            word = model.get_buffer(key)
        else:
            continue
        if not word.is_contiguous() or list(word.shape) != value['shape'] or list(word.stride()) != value['stride']:
            raise ValueError('pinned storage layout differs from the graph')
        bound[value['storage']] = word.detach().view(-1)
    output = graph['values'][graph['outputs']['tensor']]
    allocated = torch.empty(output['shape'], device=inputs[0].device, dtype=torch.float32)
    if list(allocated.stride()) != output['stride'] or output['storage_offset'] != 0:
        raise ValueError('the reference output is not the contiguous full-model allocation')
    bound[output['storage']] = allocated.view(-1)
    if set(bound) != {p.name for p in pipeline.plan.public_params}:
        raise ValueError('the captured public tensors do not cover this original pipeline')
    return bound, allocated


def comparison(torch, candidate, reference):
    if not bool(torch.isfinite(reference).all()) or not bool(torch.isfinite(candidate).all()):
        raise RuntimeError('full-model comparison produced a nonfinite word')
    error = (candidate - reference).abs()
    # KernelBench's tight and loose model gates use matching absolute/relative tolerances.
    ratio = float((error / (1e-4 + 1e-4 * reference.abs())).amax())
    return dict(max_abs=float(error.amax()), error_over_tight=ratio,
                tier='tight' if ratio <= 1 else 'loose' if ratio <= 100 else 'outside')


def timed(torch, fn, repeats):
    # Include the host synchronization and branch decision on every independent input.
    fn()
    torch.cuda.synchronize()
    samples = []
    for _ in range(repeats):
        started = time.perf_counter()
        fn()
        torch.cuda.synchronize()
        samples.append(1000 * (time.perf_counter() - started))
    return median(samples)


def replay(args):
    import torch
    original, fused, info, mma = open_artifacts(args.original, args.core)
    norm_model = info['model'] if fused.plan.stages[0].subgraph_binding['params'].get('norm_inputs') else None
    if torch.cuda.get_device_capability() != (9, 0):
        raise ValueError('the archived build requires a Hopper GPU')
    # CompiledPipeline.load uses the current driver context, and querying the capability does
    # not create one: without this allocation cuModuleLoadData fails with code 201.
    torch.empty(1, device='cuda')
    original.load()
    fused.load()
    initial = torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32
    if initial != (False, True):
        raise RuntimeError(f'expected Torch Default matmul=False and cuDNN=True, got {initial}')
    within_tolerance = True
    try:
        with torch.inference_mode():
            for seed in args.seed:
                model, inputs, graph = pinned_model(torch, info['model'], seed, args.data)
                # This control explicitly changes the pinned projection weights, keeping actual
                # prefix/suffix execution and the same external input tensor.
                if args.control == 'bounded':
                    projection = getattr(model, 'attn', model).c_attn
                    projection.weight.mul_(0.125)
                    projection.bias.mul_(0.125)
                elif args.control == 'above-norm':
                    getattr(model, 'attn', model).c_attn.bias[:96].fill_(3.5)
                elif args.control == 'noncanonical-mask':
                    getattr(model, 'attn', model).bias[0, 0, 0, 1] = 1.0
                buffers, out = bind_pinned(torch, original, model, inputs, graph)
                prepared = original.prepare(buffers)
                parts = {key: root_tensor(torch, original, buffers, value) for key, value in info['boundary'].items()}
                start, stop, end = info['start'], info['stop'], len(info['stages'])
                guarded = GuardedAttentionLaunch(prepared_group(prepared, 0, start), fused.prepare(parts),
                    prepared_group(prepared, start, stop), prepared_group(prepared, stop, end),
                    parts['q'], parts['k'], parts['v'], parts['mask'].view(1024,1024)[:512,:512], qk_bound=4.0 if norm_model else 1.0, native_mma=mma, norm_model=norm_model)
                handle = torch.cuda.current_stream().cuda_stream
                fallback_run = lambda: prepared.launch(stream=handle)
                fallback_run()
                expected_original = out.clone()
                out.fill_(float('nan'))
                branch = guarded.launch(stream=handle)
                actual = out.clone()
                if not bool(torch.isfinite(actual).all()):
                    raise RuntimeError('the guarded model left a poisoned or nonfinite output')
                if not bool(torch.isfinite(expected_original).all()):
                    raise RuntimeError('original KCert reference produced a nonfinite output')
                if branch == 'original' and not torch.equal(actual.view(torch.int32), expected_original.view(torch.int32)):
                    raise RuntimeError('selected original fallback changed output bits')
                if args.control == 'bounded' and branch != 'fused' or args.control in ('noncanonical-mask','above-norm') and branch != 'original':
                    raise RuntimeError(f'incorrect dispatch for {args.control}: {branch}')
                bins = None
                if norm_model:
                    from .guarded import norm_rows
                    bins = [int(x) for x in norm_rows(torch, parts['q'], parts['k'], norm_model)]
                maxima = [float(parts[k].abs().amax()) for k in ('q','k','v')]
                def dispatch():
                    if guarded.launch(stream=handle) != branch:
                        raise RuntimeError('dispatch changed on the same model input')
                original_tf32 = info.get('original_track', 'strict') == 'tf32'
                variant = fused.plan.stages[0].subgraph_binding['variant']
                candidate_tf32 = variant.startswith('tf32')
                executed_tf32 = original_tf32 if branch == 'original' else candidate_tf32
                torch.cuda.reset_peak_memory_stats()
                common = dict(model=info['model'], original_track=info.get('original_track', 'strict'),
                              fused_track=variant, seed=seed, control=args.control, branch=branch,
                              qkv_absmax=maxima, max_row_squared_bins=bins, norm_model=norm_model,
                              original_max_abs=float((actual-expected_original).abs().amax()), device=torch.cuda.get_device_name(), torch_version=torch.__version__,
                              kcert_guarded_ms=timed(torch, dispatch, args.repeats),
                              kcert_original_ms=timed(torch, fallback_run, args.repeats))
                common['kcert_peak_allocated_bytes'] = torch.cuda.max_memory_allocated()
                for name, flags in [('default', initial), ('tf32-on', (True,True))]:
                    torch.cuda.reset_peak_memory_stats()
                    torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = flags
                    reference = model(*inputs)
                    torch.compiler.reset()
                    compiled = torch.compile(model, fullgraph=True)
                    compiled_output = compiled(*inputs)
                    eager_check = comparison(torch, actual, reference)
                    compiled_check = comparison(torch, actual, compiled_output)
                    original_eager = comparison(torch, expected_original, reference)
                    original_compiled = comparison(torch, expected_original, compiled_output)
                    within_loose = all(c['tier'] != 'outside' for c in (eager_check, compiled_check))
                    within_tolerance &= within_loose
                    print(json.dumps(dict(common, torch_mode=name, torch_flags=flags,
                          torch_eager_ms=timed(torch, lambda: model(*inputs), args.repeats),
                          torch_compiled_ms=timed(torch, lambda: compiled(*inputs), args.repeats),
                          torch_eager_check=eager_check, torch_compiled_check=compiled_check,
                          original_eager_check=original_eager, original_compiled_check=original_compiled,
                          torch_peak_allocated_bytes=torch.cuda.max_memory_allocated(),
                          both_within_loose=within_loose, matched_track=flags[0] == executed_tf32,
                          matched_candidate_track=flags[0] == candidate_tf32,
                          matched_original_track=flags[0] == original_tf32)), flush=True)
        if not within_tolerance:
            raise RuntimeError('a full-model output exceeded the KernelBench loose tolerance')
    finally:
        original.close()
        fused.close()
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = initial


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--build', type=int, choices=(43,44))
    action.add_argument('--replay', action='store_true')
    parser.add_argument('--original', type=Path, required=True)
    parser.add_argument('--archive-track', choices=('strict','tf32'), default='strict', help='archived original schedule for --build')
    parser.add_argument('--core', type=Path)
    parser.add_argument('--data', type=Path, default=ROOT/'outputs/l3-cpu-start')
    parser.add_argument('--seed', type=int, nargs='+', default=[1907,1234])
    parser.add_argument('--repeats', type=int, default=3)
    parser.add_argument('--control', choices=('pinned','bounded','noncanonical-mask','above-norm'), default='pinned')
    args = parser.parse_args()
    if args.build:
        save_original(args.build, args.original.resolve(), args.archive_track)
    elif args.core and args.repeats >= 1:
        replay(args)
    else:
        parser.error('--replay requires --core and positive --repeats')


if __name__ == '__main__':
    main()
