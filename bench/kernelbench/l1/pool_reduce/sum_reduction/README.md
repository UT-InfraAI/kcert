# KernelBench FP32 middle-dimension sum

This study tracks [issue #237](https://github.com/ut-infraai/kcert/issues/237), part of [campaign #234](https://github.com/ut-infraai/kcert/issues/234).
The pinned upstream model computes `torch.sum(x, dim=1, keepdim=True)` on FP32 input `[128,4096,4095]`.
The complete input occupies 8,587,837,440 bytes and the output shape is `[128,1,4095]` (524,160 elements).
[problem.json](problem.json) records source, evaluator and MIT-license identities.

The pinned evaluator uses `torch.allclose(reference, candidate, atol=1e-4, rtol=1e-4)` for FP32, with `equal_nan=False`.
Its comment about historical `1e-2` tolerance does not describe this revision's actual FP32 setting.

## Source and numerical boundary

The [source](source.mlir) is an ordinary rank-one-buffer MLIR implementation with two independent output loops and an increasing-row FP32 carry, initialized to positive zero.
The small checked capacity is `[2,4,5]`; [workload.py](workload.py) generates the unchanged original shape with the same source structure and caller conditions.
The [contract](contract.json) permits zero through two active batches in the small fixture, with initialized readonly input, disjoint writable output and no input-value restrictions.
The compact [witness](witness.json) uses zero active batches only to establish satisfiability; it does not establish full native correctness or performance.

The KDSL source trace is strict FP32 addition in increasing row index, rounded after each addition.
All optimization plans preserve this exact trace; no floating reassociation, approximate arithmetic, dtype narrowing or fast-math flag is introduced.
The upstream Python operator specifies the sum operation but does not specify a CUDA addition tree.
Finite comparison against the actual upstream PyTorch model is recorded separately from the KDSL source-refinement proof.
No universal equivalence to every PyTorch summation implementation is claimed.
In particular, cancellation can make different FP32 trees disagree beyond the upstream tolerance; a future tree-changing pass needs a source-bound numerical policy and any necessary exact fallback.

## Reproduce

Use the [existing toolchain procedure](../../../../../docs/REPRODUCTION_GUIDE.md), building proof objects and public compilers from this checkout.
On the current host, explicitly select its pins after activation:

```sh
. <toolchain>/activate
export KCERT_TOOLCHAIN_PINS=<toolchain>/hosts/a100-host/toolchain_pins.json
make Makefile.coq
make -f Makefile.coq -j4 extract/Extraction.vo
python3 extract/build_public.py
python3 extract/build_public.py --backend native
```

`run.py` checks all initialized caller bytes against an independent NumPy ordered-FP32 oracle, including signed zeros, cancellation, mixed magnitudes, subnormals, odd output-column tails, singleton reductions and inactive outputs.
It also reconstructs the registered history in a fresh compiler session.

```sh
python3 bench/problems/kernelbench_sum_reduction/run.py \
  --output outputs/sum-237/model
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_sum_reduction/run.py --native --narrow --unroll 16 \
  --output outputs/sum-237/native
```

For a full-shape study, generate every original-shape input using a seeded CPU `torch.rand` generator, streaming by batch.
Generation also computes every output independently with ordered FP32 additions and a separate FP64 diagnostic sum.
Generated input files occupy about 8 GiB; temporary immutable caller snapshots require additional disk space.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_sum_reduction/experiment.py \
  --output outputs/sum-237/full --data outputs/sum-237/full-data \
  --plans narrow-u16 --label confirmed --repetitions 40 --rounds 2
```

The runner first admits the complete source, applies registered column tiling and optional bounded unroll hints, reconstructs each history in a fresh process, and builds the exact compiler emission with source-derived native argument facts.
Native validation checks every input byte, every output element, inactive bytes and guards.
Candidate outputs must match the independent strict FP32 oracle bitwise and meet the pinned PyTorch criterion.
The actual upstream model and warmed `torch.compile` model are measured alongside candidates using matched resident device-event scopes; synchronized host latency is reported separately.
For the selected schedule's instrumented small-caller check, use `compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 --error-exitcode 99` before the same Python command, adding `--smoke` and a distinct output directory. The zero launch timeout lets instrumentation wait while another authorized task holds the shared GPU lock.

All required native GPU phases use physical GPU 1 and `/tmp/kcert-gpu.lock`.
Other authorized processes may retain idle contexts; the runner records all process and device conditions.

Generated receipts, binaries, complete validation records and raw timing samples remain under the specified `outputs/` directories.
The report states which gates have actually completed and any remaining performance or capability gap.
