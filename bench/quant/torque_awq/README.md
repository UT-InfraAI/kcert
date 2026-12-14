# Torque-layout AWQ source and registered schedules

This package holds the Torque-layout AWQ source, its contract and two registered schedules.
The parent task is [kdv #168](https://github.com/ut-infraai/kcert/issues/168).

`Shape.source()` emits ordinary source MLIR. Each output has 32 FP32 carries.
Carry `lane` visits `1024*tile + 32*lane + j`, with `j` increasing from 0 to 31.
Each term computes FP32 dequantization, then an explicit FP32 FMA. The final
31 additions follow the descending 16, 8, 4, 2, 1 tree. A bounded tail omits
inactive lanes before any load.

The layouts match the audited Torque source:

| Buffer | Layout |
| --- | --- |
| qweight | `[N, K/8]`, consecutive K nibbles |
| qzeros | `[N, ceil((K/128)/8)]`, packed zero points |
| scales | FP16 `[N, 8*ceil((K/128)/8)]` |
| activation | FP16 `[K]` |
| output | FP16 `[N]` |

The input contract requires positive K divisible by 128, positive N, initialized
input storage, and output separation from all inputs. It states 16-byte alignment
for weights and activations. The vector-count argument is zero or one. A zero
count leaves output bytes untouched. The original KDSL AWQ package has its own
layout and numerical policy; this package has a separate source contract.

`chain.compile_prefix()` uses two registered proposals:

1. `integer.pack_int4_fp32` with an empty site list finds all eligible pairs.
   An explicit site list selects one adjacent pair instead. Actual source
   prefixes must establish the same loaded word, mask 15, and shifts separated
   by 16 bits. Both output values remain FP32. Every macro is checked again
   at emission after later transformations.
2. `loop.map_output_folds` maps independent outputs to threads. It keeps all
   32 carries and their arithmetic order within each output thread.

The second step does not distribute carries across a warp.

## Registered 7-pass serial-to-distributed schedule

`Shape.serial_source()` emits a fully serial, single-accumulator FP32 FMA reference kernel (one sequential `scf.for` loop over `k` per output column with 8-nibble weight unpacking, groupwise scales/zeros, and final `arith.truncf : f32 to f16` store), paired with `Shape.serial_contract()` (`kcert.source-contract/v2` with FP16 finite-magnitude value premises on `scales` and `activation`) and the independent serial oracle `serial_expected()` / `serial_output_budgets()` in `reference.py`.

`test/local/check_torque_awq_distributed_native.py` proves end-to-end numerical refinement from `Shape.serial_source()` under `fp16-reassociated-fma/v1` through the 7-pass schedule:

1. `floating.reassociate_fma_carries` (`[32]`) splits the serial FP32 FMA accumulator into 32 interleaved FP32 carries and the descending `16, 8, 4, 2, 1` XOR reduction tree under `fp16-reassociated-fma/v1`.
2. `loop.distribute_carries` gives each warp lane one of the 32 carries.
3. `gpu.coalesce_workgroups` with `[8]` and `gpu.coarsen_participants` with `[2]` give each block 128 threads and two outputs per warp.
4. `loop.fuse_current_readonly_members` shares the activation reads of both outputs.
5. `integer.pack_int4_fp32` decodes weight pairs with packed FP16 arithmetic.
6. `memory.fp16.vector_load` reads each lane's eight activations with one sixteen-byte load; see the [vector load guide](../../../src/forms/fp16_vector_load/README.md).

On an A100 80GB PCIe at 4096×4096, the 7-pass serial-to-distributed kernel emits the exact same 584 SASS instructions (`0` extra instructions) and achieves 10.40 µs median latency (matching the 6-pass exact kernel at 10.42 µs).

## Registered distributed schedule (6-pass exact)

Starting from the pre-factored 32-carry `Shape.source()` under `exact`, steps 2–7 above form the 6-pass exact schedule.

Use `--coalesce 8 --coarsen 2 --scoped-fuse --decoder --vector-load` for this schedule.
The script checks complete outputs and caller bytes against a scalar oracle at small shapes, and `--build-only` stops after the native build.
The contract-facts build assumes the contract's sixteen-byte alignment, so the vector load needs no runtime fallback.

On an A100 80GB PCIe this schedule is faster than Torque V9 on every report shape.
Each row times both kernels in one run of the pinned V9 benchmark driver (a 64-launch CUDA graph, median of 17 samples) after a bit-exact output check:

| K×N | registered µs | V9 µs |
| --- | --- | --- |
| 4096×4096 | 10.40 | 10.74 |
| 4096×11008 | 22.14 | 22.42 |
| 11008×4096 | 23.79 | 24.86 |
| 4096×12288 | 25.15 | 25.68 |
| 5120×5120 | 13.90 | 14.58 |
| 5120×13824 | 37.44 | 38.86 |
| 13824×5120 | 39.47 | 41.79 |

`registered_exact_replay_preserves_complete_memory` proves equality of complete
caller-memory outcome sets for every accepted exact schedule. Acceptance requires
an actual retained exact-execution history. Empty numerical slots and a zero
recipe cannot supply that evidence. The generic gateway theorem is closed under
the global context. The instantiated catalog also includes the existing exact
half-dot FMA pass, so its audit lists the same four reviewed mathematical
foundations as the previous numerical catalog.

The INT4 decoder has a separate theorem for every 32-bit word. Its packed FP16
arithmetic gives the exact small integer codes before FP32 conversion. Native
tests check the emitted binary on an A100. They are finite conformance checks;
the source refinement theorem does not verify LLVM, PTX assembly, or GPU hardware.

Run `make torque-awq-registered-regression` with the pinned Rocq/LLVM toolchain.
Run `test/local/check_raw_int4_native.py --output DIR` and
`test/local/check_torque_awq_prefix_native.py --output DIR` on an A100 for the
native checks. The latter compares complete outputs and initialized caller bytes
against an independent scalar FMA oracle. It also checks external allocation
guards and a fresh replay receipt.
