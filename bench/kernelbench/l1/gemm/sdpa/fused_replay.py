"""Build or replay a Hopper cubin and compare a bounded contiguous attention core on GH200."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path

from bench.kernelbench.l1.gemm.sdpa.fused_online import check_inputs, check_structural_mask, session
from kcert.launch import CompiledPipeline


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--build-only', action='store_true')
    mode.add_argument('--replay', action='store_true', help='load the checked cross-built Hopper cubin')
    parser.add_argument('--batch', type=int, default=2)
    parser.add_argument('--heads', type=int, default=2)
    parser.add_argument('--length', type=int, default=65)
    parser.add_argument('--dim', type=int, default=32)
    parser.add_argument('--archived-tf32-source', action='store_true', help='bind the original TF32 GPT graph and its three-FMA PV')
    parser.add_argument('--gpt-capture', type=int, choices=(43, 44), help='use the original six GPT stages and pitched external mask')
    parser.add_argument('--gpt-causal', action='store_true', help='replay the structural causal core of the #43/#44 geometry')
    parser.add_argument('--model', type=int, choices=(28, 32), help='use the four packed stages from the archived L3 pipeline')
    parser.add_argument('--causal', action='store_true')
    parser.add_argument('--cooperative', action='store_true', help='lower a packed four-stage dense L3 attention source')
    parser.add_argument('--tf32-qk', action='store_true', help='use TF32-RNA Q and K with FP32 softmax and PV')
    parser.add_argument('--mma', dest='native_mma', action='store_true', help='use a Hopper TF32 warp-matrix QK tile')
    parser.add_argument('--pruned', action='store_true', help='prune idle warp work and distribute strict or native QK/PV')
    parser.add_argument('--norm-inputs', action='store_true', help='check per-vector Q/K integer norm caps and wider signed V')
    parser.add_argument('--wide-inputs', action='store_true', help='use the shape- and scale-dependent Q/K magnitude bound')
    parser.add_argument('--scale', type=float)
    parser.add_argument('--seed', type=int, nargs='+', default=[1907, 1234])
    parser.add_argument('--repeats', type=int, default=21)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error('--repeats must be positive')
    if args.norm_inputs and args.gpt_capture is None:
        parser.error('--norm-inputs is available for the archived GPT cuts')
    if args.norm_inputs:
        args.wide_inputs = True
    if args.archived_tf32_source and (args.gpt_capture is None or not args.native_mma):
        parser.error('--archived-tf32-source requires --gpt-capture with --mma')
    if args.gpt_capture is not None and (args.gpt_causal or args.scale is not None):
        parser.error('--gpt-capture selects the exact source scale and pitched mask')
    if args.gpt_causal or args.gpt_capture is not None:
        if args.model is not None:
            parser.error('--gpt-causal selects a distinct causal geometry')
        args.batch, args.heads, args.length, args.dim = 128, 8, 512, 96
        args.cooperative, args.causal = True, True
    if args.model is not None:
        from bench.kernelbench.l1.gemm.sdpa.materialized import SCENES
        (pairs, args.length, args.dim), _ = SCENES[args.model]
        args.batch, args.heads = pairs, 1
        args.cooperative = True
    if args.pruned:
        args.cooperative = True
    if args.native_mma:
        args.cooperative, args.tf32_qk = True, True
    if args.wide_inputs and not args.cooperative:
        parser.error('--wide-inputs requires --cooperative')
    if args.tf32_qk and not args.cooperative:
        parser.error('--tf32-qk requires --cooperative')
    structural = args.cooperative and (args.causal or args.scale not in (None, 1.0))
    if args.model and structural:
        parser.error('the packed materialized source uses dense attention with unit score scale')
    scale = args.scale if args.scale is not None else (1.0 if args.cooperative and not structural else 1 / math.sqrt(args.dim))
    from bench.kernelbench.l1.gemm.sdpa.materialized import input_power
    args.qk_power = input_power(args.dim, scale if structural else None, args.wide_inputs)
    norm_model = args.gpt_capture if args.norm_inputs else None
    if args.norm_inputs:
        args.qk_power = 2
    shape = (args.batch, args.heads, args.length, args.dim)
    signature = {'shape': list(shape), 'scale': scale, 'causal': args.causal}
    if norm_model is not None:
        signature['norm_model'] = norm_model
    if args.gpt_capture is not None:
        signature['l3_gpt_six_stages'] = args.gpt_capture
        if args.archived_tf32_source:
            signature['archived_tf32_source'] = True
    if args.model is not None:
        signature['l3_model'] = args.model
    if args.cooperative:
        signature['schedule'] = ('structural-cooperative' if structural else 'packed-cooperative') + ('-tf32-qk' if args.tf32_qk else '')
    if args.pruned:
        signature['pruned_warp_tiles'] = True
    if args.native_mma:
        signature['matrix_instruction'] = 'mma.sync.m16n8k8.tf32'
    if args.wide_inputs:
        signature['qk_magnitude_below_power'] = args.qk_power
    record = args.build / 'sdpa-cubin.json'
    if args.replay:
        stored = json.loads(record.read_text())
        if stored['signature'] != signature:
            parser.error('the requested geometry differs from the built kernel')
        pipe = CompiledPipeline.from_build(args.build, compile_cubins=False)
        cubin = args.build / 'cubins' / 'attention.cubin'
        for path in (args.build / 'manifest.json', args.build / 'attention.mlir', cubin):
            if hashlib.sha256(path.read_bytes()).hexdigest() != stored['sha256'][path.name]:
                raise ValueError(f'artifact hash mismatch for {path}')
        pipe.cubins['attention'] = cubin
    else:
        if args.gpt_capture is not None:
            from bench.kernelbench.l1.gemm.sdpa.gpt_capture import session as archived_gpt
            s = archived_gpt(args.gpt_capture, archive_track='tf32' if args.archived_tf32_source else 'strict', norm_inputs=args.norm_inputs, tf32=args.tf32_qk, native_mma=args.native_mma, wide_inputs=args.wide_inputs, pruned=args.pruned)
        elif args.cooperative and not structural:
            from bench.kernelbench.l1.gemm.sdpa import materialized
            s = materialized.session(args.batch * args.heads, args.length, args.dim, tf32=args.tf32_qk, model=args.model,
                                     wide_inputs=args.wide_inputs, native_mma=args.native_mma, pruned=args.pruned)
        else:
            s = session(args.batch * args.heads, args.length, args.dim, scale=scale, causal=args.causal,
                        cooperative=structural, tf32=args.tf32_qk, wide_inputs=args.wide_inputs, native_mma=args.native_mma, pruned=args.pruned)
        receipt = s.build(args.build)
        # Preserve the checked emission and make the cross-build relocatable.
        manifest = json.loads(receipt.manifest_path.read_text())
        for stage in manifest['stages']:
            stage['artifact'] = Path(stage['artifact']).name
        receipt.manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True)+'\n')
        pipe = CompiledPipeline.from_build(receipt.manifest_path)
        cubin = pipe.cubins['attention']
        paths = (receipt.manifest_path, args.build / 'attention.mlir', cubin)
        record.write_text(json.dumps({'signature': signature,
                                      'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}, indent=2)+'\n')
        if args.build_only:
            print(record)
            return
    import torch
    import torch.nn.functional as F
    from bench.kernelbench.l1.gemm.sdpa.replay_checks import check_caller, graph_median_ms, guarded_tensor

    if args.gpt_capture is not None:
        mask_root = torch.ones(1024, 1024, device='cuda', dtype=torch.float32).tril_()
        mask = mask_root[:args.length, :args.length]
        check_structural_mask(mask, args.length, canonical=True)
    elif args.gpt_causal:
        # The archived model tests mask == 0 before filling scores with -infinity.
        mask = torch.ones(args.length, args.length, device='cuda', dtype=torch.float32).tril_()
        check_structural_mask(mask, args.length)
    initial = torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32
    if initial != (False, True):
        raise RuntimeError(f'archived Torch Default requires matmul TF32 off and cuDNN TF32 on, found {initial}')
    if torch.cuda.get_device_capability() != (9, 0):
        raise RuntimeError('this confirmation requires Hopper hardware')
    if args.native_mma:
        distributed_pv = '%pv_t = math.fma' in (args.build / 'attention.mlir').read_text()
        candidate_name = 'warp tensor-core TF32 QK, FP32 online softmax, ' + ('warp-striped FP32 PV' if distributed_pv else 'row-owner FP32 PV')
        tolerance = 0.027
    elif args.tf32_qk:
        candidate_name = 'software TF32-RNA QK, FP32 online softmax/PV'
        tolerance = 0.027 if args.wide_inputs else 0.0144
    else:
        candidate_name = ('warp-distributed strict FP32 QK/PV' if args.pruned else
                          'strict FP32 cooperative 64x64' if args.cooperative else 'strict FP32 ordered-FMA scalar schedule')
        tolerance = 1e-4
    if norm_model:
        tolerance = 0.11 if args.tf32_qk else 1e-4
    report = {
        'device': torch.cuda.get_device_name(), 'torch': torch.__version__, 'shape': shape,
        'graph_replays': args.repeats, 'l3_model': args.model,
        'structural_causal_geometry': [43, 44] if args.gpt_causal else None,
        'scale': scale, 'causal': args.causal, 'candidate': candidate_name, 'pruned_warp_tiles': args.pruned,
        'qk_magnitude_below_power': args.qk_power, 'comparison_atol': tolerance,
        'cubin_sha256': hashlib.sha256(cubin.read_bytes()).hexdigest(), 'measurements': [],
    }
    if norm_model:
        radius = 4
        source_factor = 0.006 if args.archived_tf32_source else 0.027 if args.native_mma else 0.0062
        report['proved_source_atol'] = radius * source_factor
        report['norm_model'] = norm_model
    if args.gpt_capture is not None:
        report['l3_gpt_six_stages'] = args.gpt_capture
        report['external_mask_pitch'] = 1024
        report['torch_reference'] = 'original QK, scale, masked_fill, softmax, PV'
    try:
        for seed in args.seed:
            rng = torch.Generator().manual_seed(seed)
            qk_span = 1.98 * 2**args.qk_power
            spans = (qk_span, qk_span, 1.99)
            if norm_model:
                spans = (2.80, 2.80, 7.9)
            q, k, v = [((torch.rand(shape, generator=rng) - 0.5) * magnitude).cuda() for magnitude in spans]
            if not norm_model:
                check_inputs(q, k, v, power=args.qk_power, no_subnormal=args.native_mma)
            packed_k = k.transpose(-1, -2).contiguous() if args.cooperative and (not structural or args.gpt_capture is not None) else k
            if norm_model:
                from bench.kernelbench.l1.gemm.sdpa.guarded import guarded_words
                if not guarded_words(torch, q, packed_k, v, mask if args.gpt_capture is not None else None,
                                     qk_bound=4.0, native_mma=args.native_mma, norm_model=norm_model):
                    raise ValueError('the generated packed attention operands exceed the norm domain')
            q_view, q_guard = guarded_tensor(torch, q, initialized=True)
            k_view, k_guard = guarded_tensor(torch, packed_k, initialized=True)
            v_view, v_guard = guarded_tensor(torch, v, initialized=True)
            out, out_guard = guarded_tensor(torch, q, initialized=False)
            guards = (q_guard, k_guard, v_guard, out_guard)
            inputs = (("Q", q_view, q), ("K", k_view, packed_k), ("V", v_view, v))
            scalars = {} if args.cooperative and not structural else {'active': args.batch * args.heads * args.length}
            bindings = {'q': q_view, 'k': k_view, 'v': v_view, 'out': out}
            if args.gpt_capture is not None:
                mask_view, mask_guard = guarded_tensor(torch, mask_root, initialized=True)
                bindings['mask'] = mask_view
                guards += (mask_guard,)
                inputs += (('mask', mask_view, mask_root),)
                scalars = {}
            plan = pipe.prepare(bindings, scalars)
            def candidate():
                plan.launch(stream=torch.cuda.current_stream().cuda_stream)
            def baseline(q, k, v):
                if args.gpt_capture is not None:
                    scores = (q @ k.transpose(-2, -1)) * scale
                    return torch.softmax(scores.masked_fill(mask.eq(0), -math.inf), dim=-1) @ v
                return F.scaled_dot_product_attention(q, k, v, is_causal=args.causal, scale=scale)
            candidate()
            candidate_ms = graph_median_ms(torch, candidate, args.repeats, out=out)
            check_caller(torch, guards, inputs)
            for name, flags in [('default', initial), ('tf32-on', (True, True))]:
                torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = flags
                torch.compiler.reset()
                compiled = torch.compile(baseline, fullgraph=True)
                eager = baseline(q, k, v)
                reference = compiled(q, k, v)
                # With the materialized GPT reference, Torch TF32 can also round V
                # in PV. The strict candidate's matched Default check stays at
                # 1e-4. Report the alternate arithmetic comparison independently.
                cross_mode = args.gpt_capture is not None and flags[0] and not args.tf32_qk
                atol = 0.0062 if cross_mode else tolerance
                torch.testing.assert_close(out, reference, rtol=1e-4, atol=atol)
                torch.testing.assert_close(out, eager, rtol=1e-4, atol=atol)
                eager_ms = graph_median_ms(torch, lambda: baseline(q, k, v), args.repeats)
                elapsed = graph_median_ms(torch, lambda: compiled(q, k, v), args.repeats)
                report['measurements'].append({'seed': seed, 'torch_mode': name, 'matmul_tf32': flags[0],
                                                'cudnn_tf32': flags[1], 'candidate_ms': candidate_ms, 'checked_atol': atol,
                                                'matched_track': bool(flags[0]) == args.tf32_qk,
                                                'torch_compile_ms': elapsed, 'torch_eager_ms': eager_ms,
                                                'max_abs_error': (out-reference).abs().max().item(),
                                                'eager_max_abs_error': (out-eager).abs().max().item(),
                                                'guarded_buffers': len(guards), 'unchanged_inputs': len(inputs),
                                                'captured_output_bitwise': True})
    finally:
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = initial
        pipe.close()
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
