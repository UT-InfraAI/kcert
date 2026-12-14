# Dilated FP32 MaxPool1d

This package preserves KernelBench Level 1 problem 41 at revision
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1`.
The source, MIT license, and
[hash record](problem.json) retain the upstream input and operation.
The full input is `64 x 192 x 65536`; the output is `64 x 192 x 65523`.
Window size is eight, stride one, padding four, and dilation three.
Padding supplies negative infinity. The upstream docstring's zero-padding
claim does not describe the actual PyTorch operation.

The [serial MLIR](source.mlir) uses two channels of length 24 for complete
small tests. The [generator](fixture.py) creates the unchanged original shape.
Channels flatten batch and feature: `channel = batch*192 + feature`.
Input and output addresses are `channel*length + j` and
`channel*output_length + position`.
The mathematical window index is `j = position - 4 + 3*lane`.

Every physical load uses `(position + 3*lane + length - 4) mod length`.
This address is inside the channel, including for padding lanes.
The source selects negative infinity when the biased index is below `length`
or at least `2*length`. For valid lanes the remainder equals `j`.
The shared [address laws](../../../../../src/analyses/base/PaddedWindow.v) prove these equations,
bounds, and padding selection for arbitrary positive lengths and window parameters.
Actual source admission uses the existing bounded arithmetic and remainder rules.

The [contract](contract.json) permits every FP32 bit pattern, zero through the
full capacity of active channels, and separate input/output allocations.
All input bytes are initialized and readable. Output is writable.
Inactive output cells and allocation tails remain visible.
The numerical policy is exact. The source retains the first equal maximum,
including signed-zero bits, and the last encountered NaN's original bits.
These rules match finite probes of the pinned A100 PyTorch pooling backend.
They define the MLIR's source behavior independently of framework guarantees.
The [oracle](reference.py) uses storage bits and direct mathematical indices.

Run complete modeled cases, fresh replay, and caller refusal checks:

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_max_pool1d/run.py --output outputs/issue61/model
```

On the [authorized pinned host](../../../../../docs/REPRODUCTION_GUIDE.md#environment),
add `--native` for complete serial/mapped allocation checks and PyTorch probes.
Use `--full` for full-domain admission with an explicitly zero-active compact
witness. That probe does not execute the original workload.

Issue [#61](https://github.com/ut-infraai/kcert/issues/61) owns the study.
Exact floating literals are the shared dependency
[#63](https://github.com/ut-infraai/kcert/issues/63), coordinated with #59.

**Status (#555): win, exact.** The contract-facts continuation
selects a tiled, narrowed, ordered-max schedule with contract-derived native facts.
In two fresh processes (seeds 20261026 and 20261154) it takes 4.836–4.848 ms against `torch.compile`
5.553–5.713 ms and eager 17.58–17.73 ms: **1.147–1.180× over the faster baseline** in the device-event and
CUDA-graph scopes. Every output word equals eager PyTorch, including the exceptional signed-zero and NaN inputs.
The output-fold study below (0.62× of `torch.compile`) is kept as the earlier record.
Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The completed study report selects
`12288 x 512`. Fresh full-shape confirmation gives 9.1658 ms median event
latency, versus 17.5406 ms eager PyTorch (1.91 times faster). The compiled
finite-input comparator takes 5.6704 ms and changes a signed-zero tie on
exceptional inputs. Both policies and that limit are explicit in the report.
All 90 complete small modeled/native callers, original-shape finite and
exceptional comparisons, inactive/one/zero channel checks, fresh replay,
149 public tests, 4,560 closed strict entries and 169 reviewed numerical
sets pass. Raw records, exact MLIR/build identities and the latency graph
are saved with the report.
