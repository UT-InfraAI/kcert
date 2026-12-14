# AWQ optimization report

Target: NVIDIA A100 80 GB PCIe.

The selected wide AWQ dequantization kernel runs in **31.512 microseconds**.
The checked pass pipeline supplies a **4.24 times speedup** over the fresh parallel scalar control.
The matched pinned vLLM reference runs in **30.680 microseconds**.
Our selected kernel is **2.7% slower** in that comparison.

The study covers standalone INT4-to-FP16 dequantization.
It starts with prepared quantized weights, zero points, and scales.
Quantization calibration, unquantized-model accuracy, and fused matrix multiplication require separate studies.

The work has three costs: shared proof development, candidate preparation, and GPU execution.
Saved benchmark records supply the measured costs.

## 1. Define the source computation and caller contract

We started with a small serial MLIR program for a **256-by-8** matrix.
Each 32-bit packed word contains eight INT4 weights.
The program computes each lane in this order:

```text
weight = extract the lane's four weight bits
zero = extract the lane's four zero-point bits
difference = weight - zero
output = round_f16(convert_i32(difference) * scale)
```

The difference lies between minus 15 and 15.
Its conversion to FP16 is exact.
The multiplication uses nearest-even rounding with empty fast-math flags.
The source fixes the nibble order, conversion, and arithmetic order.
The package also has an FP32 source to test shared integration.

The caller contract specifies buffer shapes, initialized input regions, alignment, the active count, and allocation separation.
The compiler uses these conditions as premises when it checks a transformation.
The witness establishes that the contract permits at least one input.
Shared admission rules establish execution properties for every input permitted by the contract.

We prepared independent expected-value calculations and finite test inputs.
The original source MLIR remained the correctness reference throughout the study.
The [small package](../bench/problems/awq_dequantize/README.md) retains its sources, contract, witness, and reference checks.

## 2. Admit the source operations

Total source admission establishes a complete modeled execution for every permitted caller.
For AWQ, this requires safe shifts, valid memory accesses, defined conversions, and terminating loops.
Several operations already had prover semantics and received shared admission rules and public compiler integration.

| Shared addition | What it establishes |
| --- | --- |
| Safe integer shifts | Constant shift amounts fit the operand width. AWQ shifts range from zero through 28 on 32-bit words. |
| Integer-to-float conversion | A defined typed integer produces a defined floating result under the existing conversion semantics. |
| Public FP16 support | Typed intake, storage, arithmetic, emission, and native comparisons expose the existing Binary16 semantics. |
| Complete arithmetic output groups | Source-derived metadata covers all eight output lanes and identifies their arithmetic provenance. |

The output-group addition supports native result comparison.
It retains exact input bytes, inactive output, guards, and non-NaN results.
Arithmetic NaN comparisons retain the existing reviewed numerical relation.

All production correctness proofs belong to shared compiler modules.
The AWQ package supplies MLIR, caller data, plans, reference checks, and measurements.
It adds no kernel-specific production theorem.
Initial admission time was not measured separately.
Later candidate preparation records include initial admission with other work.

## 3. Map complete output groups to GPU threads

The flat mapping support needed an extension for eight output cells per iteration.
The shared `loop.output-group/v1` pass gives each GPU thread ownership of a complete packed-word computation.
Its checker derives output indices from actual source instructions.

```text
word 0 writes output[0..7]
word 1 writes output[8..15]
word 2 writes output[16..23]
...
```

Shared proofs establish disjoint writes between owners.
The caller contract permits shared readonly input access and separates each input allocation from the output.
The pass preserves complete source observations across admitted GPU execution orders.
It reuses shared complete-launch initialization and grid-stride mapping.

We tested three parallel launches in each format.
The selected `2 x 128` launch uses two blocks with 128 threads each.
It reduces the FP16 event interval from **86.016 to 11.264 microseconds**.
The FP32 interval falls from **87.040 to 10.240 microseconds**.

![Small AWQ serial and grouped mapping latencies](assets/awq/small-latencies.png)

Each point has 60 samples.
These single-launch event intervals include host submission gaps.
The workload and timing method differ from the later wide study.
Compare values within each study.

Preparation for each mapped candidate took approximately **7.7 seconds**.
Preparation includes checking, fresh replay, and native compilation.
The [small mapping report](../bench/problems/awq_dequantize/optimizations/output_group/REPORT.md) retains the measurements and correctness scope.

## 4. Admit the wide layout and measure the scalar baseline

The wide package has a **4096-by-4096 FP16** output matrix and 128-row quantization groups.
It reads **2,097,152 packed words** and produces **16,777,216 output cells**.
The source uses one serial loop with eight explicit lane bodies.
The caller permits any active packed-word count from zero through capacity.

The wider indexing needs `word % 512`.
We added shared bounded unsigned remainder admission.
Its checker requires a positive constant divisor and derives a defined result within the required range.
The existing grouped mapper then handles the wide source.

We tested four scalar launches: `108 x 256`, `216 x 256`, `432 x 256`, and `8192 x 256`.
The best candidate took **133.704 microseconds**.
The matched pinned vLLM reference took **30.520 microseconds**.
Preparing each scalar candidate took approximately **8 seconds**.

Native instruction inspection showed eight scalar FP16 scale loads and eight scalar output stores per packed word.
The reference used wider memory transport.
This evidence supported adjacent FP16 transport as the next optimization hypothesis.
The study did not measure how much of the gap came from transport alone.

The [wide package](../bench/problems/awq_dequantize/wide/README.md) fixes the source and caller domain.
The [scalar baseline report](../bench/problems/awq_dequantize/wide/optimizations/baseline/REPORT.md) retains all four launch measurements and native instruction evidence.

## 5. Add guarded eight-lane FP16 transport

Eight FP16 lanes occupy 16 bytes.
We added the approved eight-lane global shape to the checked A100 transport table.
Shared proofs cover exact transport bytes, memory framing, carrier correspondence, and alignment conditions.

The caller contract retains two-byte FP16 alignment.
The emitted code checks the actual address before each packet access:

```text
if address is aligned to 16 bytes:
    transfer eight FP16 values together
else:
    use the original scalar transfers
```

The guard and scalar fallback preserve the original caller domain.
Packet transport does not require a new 16-byte caller alignment condition.
The model retains the permitted element-order contract without assuming packet atomicity.

The backend converted the initial `vector<8xf16>` load to scalar loads.
We changed the transport carrier to `vector<4xi32>` with exact bit reinterpretation.
The resulting native code contains `LDG.E.128` and `STG.E.128` instructions.

The public `memory.fp16.pack/v1` pass then connected packet formation to admission, decoded correspondence, refinement, and fresh replay.
The [transport guide](FP16_PACKET_TRANSPORT.md) explains the capability and shared proof obligations.

The shared copy and reversal tests cover aliases and actual unaligned native addresses.
They completed **864 caller cases and 1,728 launches**.
The recorded run took **664.7 seconds**, approximately 11 minutes.
This is validation time outside kernel measurements.
The canonical packing evidence retains its complete scope.

## 6. Prepare the original AWQ body for packet formation

The original body interleaves scale loads, arithmetic, and output stores:

```text
load scale0 -> compute result0 -> store result0
load scale1 -> compute result1 -> store result1
...
```

The checked schedule collects the memory operations while preserving the original arithmetic dependencies:

```text
compute access indices
load scale0 ... scale7
compute the original eight results
store result0 ... result7
```

| Shared pass work | Change | Correctness obligation |
| --- | --- | --- |
| Store scheduling | Move output stores later. | Crossed computations are independent; crossed loads access contract-separated inputs. |
| Load and SSA scheduling | Move scale loads and index definitions earlier. | Required operands remain available and dependencies are preserved. |
| Batch scheduling | Check a complete script of adjacent exchanges in one request. | Each exchange is legal and the complete-execution proofs compose. |
| Zero-index replacement | Replace the lane-zero access index `base + 0` with `base`. | Live source facts establish exact index equality. |
| Lane rematerialization | Add fresh adjacent definitions for `base + 1` through `base + 7`. | Names are fresh, indices are equal, and the candidate has sufficient modeled execution budget. |

Store, load, and batch scheduling are implemented as shared passes.
The final batch checks **1,160 adjacent exchanges**: 280 store sinks, 620 readonly swaps, and 260 load hoists.
These exchanges construct one candidate.

The batch took **0.820 seconds** on the small FP16 source.
This is a host checking measurement from that checkpoint.
Individual requests had repeated candidate intake and replay after every exchange.
The batch checks each exchange and performs final candidate admission once.

Shared SSA-frame, index-equality, zero-index replacement, scalar replay, structured execution-budget transport, and public lane rematerialization passes supply the index preparation.

Each rematerialized memory group adds 14 modeled scalar definitions.
That count does not specify additional executed GPU instructions after backend optimization.
The new definitions give the packet checker its supported adjacent index pattern.

The planner prepares stores before loads.
The current expression matcher conservatively rejects the reverse order when source constants are shared.
The accepted order retains the complete correctness checks.

The final wide plan has eight public requests:

1. Apply one scheduling batch.
2. Apply two zero-index replacements.
3. Rematerialize the store and load lane-index groups.
4. Pack the scale-load and output-store groups.
5. Map complete packed-word bodies to GPU owners.

The original source, caller schema, nibble order, arithmetic order, and numerical policy remain fixed.

## 7. Preserve packets during mapping and reuse checked caller evidence

The first packet consumer accepted serial programs.
We extended grouped mapping to preserve packet nodes and their scalar fallback branches.
Independent decoded correspondence, ownership, candidate admission, launch initialization, and refinement checks still certify the mapped candidate.

The wide attempt then exposed a serial re-intake problem.
Move checks passed, but repeated validation of large initialized caller regions overflowed the extracted OCaml stack.
The original source had already admitted with compact initialization evidence.
A larger runtime stack also failed.

The shared repair checks exact decoded parameter equality before it transports the existing checked caller evidence.
Candidate execution admission, target checks, serial launch checks, and transformation refinement remain required.
Initial intake and validation of a different caller still check that caller's evidence.
The [caller-evidence guide](SERIAL_CALLER_EVIDENCE.md) gives the construction and refusal conditions.

The wide pipeline then accepted guarded packets followed by complete GPU mapping.
The selected artifact uses 31 registers per thread and zero stack, local, and shared bytes.
The fresh scalar control uses 20 registers per thread.
The increased register count is a resource cost of the combined pipeline.

## 8. Select the final launch from measurements

We first retained `8192 x 256`, the selected scalar launch.
At full capacity, each GPU owner executes one packed-word body.
We then tested `2048 x 256`, which gives each owner four words.
The hypothesis was that fewer blocks could reduce scheduling overhead.
The smaller launch measured slower, so we retained `8192 x 256`.

We also rebuilt the parallel scalar control under the current compiler.
The final comparison therefore has two packet choices and one fresh scalar control.
The search used measured feedback rather than an exhaustive parameter sweep.

![All wide AWQ scalar and packet latency measurements](assets/awq/wide-latencies.png)

| Final candidate | GPU interval, microseconds | Matched vLLM interval, microseconds | Candidate synchronized host latency, microseconds |
| --- | ---: | ---: | ---: |
| Packets, `8192 x 256` | **31.512** | 30.680 | 39.312 |
| Packets, `2048 x 256` | 33.168 | 30.720 | 41.600 |
| Fresh scalar, `8192 x 256` | 133.760 | 30.536 | 142.401 |

Each point has three repetitions with 20 GPU samples and 20 synchronized host samples.
CUDA events surround 64 repeated resident graph launches.
The reported GPU interval divides the elapsed time by 64.
It includes device launch and graph scheduling costs with a warm resident working set.
Host latency measures one direct launch through context synchronization.
Checking, replay, builds, transfers, graph construction, and byte comparisons occur outside these samples.

Candidate and reference use the same allocations, stream, input bytes, and independent comparison oracle.
The reference is one pinned vLLM standalone implementation with its default configuration.
The final results establish this comparison on the recorded workload and timing method.

All three candidates pass ten complete native boundary comparisons.
The counts cover empty input, row boundaries, quantization-group boundaries, the final tail, and full capacity.
Timing repetitions add 36 complete comparisons before and after measurement.
The **66 comparisons** check input bytes, output, inactive output, and allocation guards.

The original formal caller domain retains its arithmetic NaN policy.
Earlier small AWQ tests retain separate arithmetic-edge evidence.
Native AWQ calls use actual CUDA allocator addresses.
The earlier shared transport tests cover actual unaligned native fallback addresses.

The [wide packet report](../bench/problems/awq_dequantize/wide/optimizations/packets/REPORT.md) retains exact MLIR, replay, receipts, PTX, SASS, and raw samples.

## 9. Account for the costs

| Cost | Recorded amount | Scope |
| --- | ---: | --- |
| Shared proof and compiler development | Development hours unrecorded | Multiple checkpoints across October 11 and 12. |
| Check the selected eight-request plan | **16.6 seconds** | Starts after initial source intake. |
| Prepare selected packet candidate | **46.1 seconds total** | Initial intake, passes, artifact, fresh replay, and native build. |
| Prepare smaller packet candidate | **46.3 seconds** | Same preparation scope. |
| Prepare fresh scalar control | **8.0 seconds** | One mapping request with intake, replay, and build. |
| Combined preparation for the three final choices | **100.4 seconds** | Sum of the recorded preparation intervals. |
| Shared canonical packet native validation | **11.1 minutes** | Copy, reversal, aliases, and alignment coverage. |
| Later complete compiler API regression runs | Approximately **12 minutes per run** | Whole-compiler checks across each recorded checkpoint. |
| Execute selected wide kernel | **31.5 microseconds** | Median graph-batched GPU event interval per launch. |

The **16.6-second** plan interval is included in the **46.1-second** preparation interval.
Do not add these intervals.
Additional native validation calls verify build receipts and replay accepted plans.
These checks make complete experiments longer than candidate preparation alone.

We did not measure each wide pass separately.
Intermediate scheduling and normalization checkpoints report correctness and resources without a new kernel latency measurement.
The **4.24 times speedup** belongs to the combined scheduling, index preparation, packet transport, and mapping pipeline.
The records do not assign a separate speedup to each pass.

The final checkpoint passes the complete Rocq build, 142 public API tests, and 113 local tests.
The strict audit checks 4,366 closed declarations with zero axioms.
All 72 reviewed numerical dependency sets remain unchanged.
Formal guarantees cover modeled admission and transformations.
Downstream compiler and physical-device correspondence remain explicit native acceptance premises.
Native comparisons exercise the recorded artifacts and finite callers.

## 10. Reuse the compiler work

The study adds shared admission rules, output ownership, scheduling, index rewriting, guarded FP16 transport, and caller-evidence reuse.
A compatible kernel supplies its source, caller contract, transformation choices, and checked premises.
The existing shared proofs justify accepted transformations.
Applying a pass reconstructs its checks and composes refinement back to the immutable source.

Further dequantization work can examine instruction counts and scale or zero-point reuse.
The [fused matrix-vector study](AWQ_GEMV_REPORT.md) now uses a separate source with explicit accumulation order.
It reuses the existing output-fold mapper and shared AWQ arithmetic support.
Its graph compares measured optimization stages and matched vLLM reference lines for both workloads.
The new GEMV capabilities cover format conversion, bounded shifts, and ordered-fold output observations.

## Evidence and graph reproduction

- [Small grouped mapping measurements](../bench/problems/awq_dequantize/optimizations/output_group/measurements.json)
- [Wide scalar measurements](../bench/problems/awq_dequantize/wide/optimizations/baseline/measurements.json)
- [Wide packet measurements](../bench/problems/awq_dequantize/wide/optimizations/packets/measurements.json)
- [Exact plotted values](assets/awq/latencies.csv)
- [Small latency graph, SVG](assets/awq/small-latencies.svg)
- [Wide latency graph, SVG](assets/awq/wide-latencies.svg)
- [Graph generator](assets/awq/plot_latencies.py)

The graph generator reads the saved measurements directly.
If Python has Matplotlib installed, run this command from the repository root:

```sh
python3 docs/assets/awq/plot_latencies.py
```

The command writes PNG graphs, SVG graphs, and the plotted CSV values beside the generator.
