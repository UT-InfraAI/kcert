# GPU execution model

KCert decides whether a transformation is legal by using a formal model of the GPU.
This page describes that model: launch coordinates, byte memory, scheduling, barriers, vector transfers, floating-point behavior and resources.
It also says which parts of the model the public compiler uses today.

The model is written as portable contracts.
A *target profile* supplies the instance for one GPU.
The examples on this page use the A100 profile, `a100@v0` (`sm_80`).
The H100 profile, `h100@v0` (`sm_90a`), supplies the same contracts for Hopper; see [targets](../guides/targets.md).

## Three layers of capability

The model, the admission rules and the passes each have their own scope:

| Layer | Purpose | Example |
| --- | --- | --- |
| Machine model | Defines execution and target laws for proofs | Byte memory, block barriers, floating-point outcomes |
| Source admission | Proves total execution of accepted source kernels | Nested bounded serial loops, initialized rank-one loads |
| Registered passes | Produce admitted rewrites with refinement proofs | Grid-stride mapping, row mapping, width-four vector transfers |

A machine capability can exist before an admission rule or a pass uses it.
For example, the model has block barriers, but the public source intake does not yet accept barriers.
Use [supported features and limits](../reference/support.md) for the subset that you can call.

## Launch coordinates

A launch has a three-dimensional grid and a three-dimensional block.
Each thread has block coordinates and thread coordinates.
The launch checker requires positive dimensions, per-dimension limits and a valid block volume.

For `grid = [2, 1, 1]` and `block = [8, 1, 1]`:

- there are 16 participants;
- `gpu.block_id x` is 0 or 1;
- `gpu.thread_id x` is 0 to 7;
- `owner = 8*block_id.x + thread_id.x` gives owners 0 to 15.

The A100 profile records a warp size of 32 and a maximum of 1,024 threads in each block.
Other limits are in [`src/spec/profiles/a100_v0/Limits.v`](https://github.com/ut-infraai/kcert/blob/main/src/spec/profiles/a100_v0/Limits.v).

A pass can choose any launch that satisfies the checked laws.
Legality gives no performance ranking between valid launches; you measure that.

## Scalar semantics

Integers are bitvectors with explicit widths.
The target index width is 64 bits.
Overflow flags on an instruction change when it is defined and which rewrites are legal.

Unflagged `i32` addition wraps:

```text
0xffffffff + 1 = 0x00000000
```

Address arithmetic needs more than defined bitvector results.
A wrapped index can be defined and still select the wrong element.
The bounded-index admission rules prove that index values stay representable and inside the derived bounds.

## Byte memory and typed views

The memory model tracks, for each allocation:

- identity and memory domain;
- liveness;
- base address and size;
- permissions;
- the value of each byte, or that the byte is uninitialized.

The A100 instance uses little-endian storage and 64-bit pointers.
Global memory is visible to the caller.
Shared memory belongs to a block, and private memory belongs to a thread.

For a zero-offset `memref<4xi32>` at base 4096:

| Element | Byte interval |
| --- | --- |
| 0 | `[4096, 4100)` |
| 1 | `[4100, 4104)` |
| 2 | `[4104, 4108)` |
| 3 | `[4108, 4112)` |

A typed load checks the view, bounds, alignment, permissions, memory domain and initialized bytes.
A store checks the matching write conditions and writes the exact bytes of the value.

The model uses one canonical virtual mapping for each allocation.
Two views can alias by referring to the same allocation.
Different virtual mappings of the same physical bytes are outside the model.

## Memory independence

Suppose iteration `i` reads input bytes `[4*i, 4*i+4)` and writes the same interval of the output.
Two different iterations then write disjoint intervals.
If the contract separates input and output, their byte ranges are also disjoint.

A shared access-event theorem proves that such accesses do not conflict.
The iteration analysis connects the theorem to the actual source instructions.
The parallel pass uses this evidence to reorder complete iterations.

A read-after-write dependency across iterations is different.
For example, `output[i] += input[j]` in a serial inner loop uses the previous accumulator value.
Serial admission proves that this code executes correctly.
A parallel reduction needs its own proof that preserves the result, which includes a numerical proof for floating-point data.

## Scheduling and completion

The model gives each thread its own control state and permits many interleavings of threads.
Saved continuations keep nested loop and branch state between steps.
Ownership and independence premises decide which steps can exchange order.

For an independent elementwise mapping:

1. Each source index has exactly one owner.
2. A finite control rank proves that each thread makes progress toward return.
3. Shared operational laws relate a canonical execution to every permitted maximal execution.

Thus the [refinement guarantee](admission.md#the-public-guarantee) holds for every permitted interleaving, not for one chosen schedule.

## Barriers and visibility

A block barrier coordinates one dynamic occurrence among all threads of a block.
A waiting thread stores the barrier occurrence and its continuation.
The block releases the barrier after all required arrivals.
Release records support reasoning about which writes a later read can see.

Consider this shared-memory pattern:

```text
thread t stores shared[t]
all threads of the block reach the same barrier occurrence
thread t loads shared[next(t)]
```

It is valid only with owned shared storage, initialized writes, uniform arrival, matching occurrences and progress.
The visibility relation must connect each read to an allowed earlier write.
A pass that moves a barrier, or moves a read across one, must prove these conditions.

!!! note "Model capability, not yet public intake"
    Barriers and scratch memory exist in the machine model.
    The public source intake does not yet accept them.
    Some fast GEMM and convolution paths use shared-memory staging and barriers inside separate tile machines; the [trust boundary](trust-boundary.md) describes those premises.

## Vector transfers

A grouped transfer of four 32-bit lanes accesses 16 contiguous bytes.
The A100 vector contract gives its alignment and representation laws.

- The vectorization pass checks 16-byte alignment at run time for each view.
- A scalar fallback handles addresses that have only the original four-byte alignment.
- The transfer law preserves the bytes of each lane but gives no atomicity.
- A full-group loop and a scalar tail together cover the original count.

## Floating-point behavior

FP16 and FP32 values keep their exact bits through storage.
Their arithmetic model includes rounding modes, signed zeros, infinities, subnormals and NaNs.
The target numerical contract states the permitted result of each instruction.
For example, an arithmetic NaN result can have more than one permitted encoding.

[Numerical correctness](numerics.md) explains exact results, proved error bounds and declared approximations.

## Resource legality

The resource checker combines:

- declared storage;
- register, shared, local and stack usage read from the binary;
- the launch dimensions;
- the limits of the loaded function.

A transformation can be valid in the model and still produce a binary that fails the resource check.
That candidate needs a different launch or code-generation choice.
Resource validity does not decide occupancy or latency; those are measured.

## What is outside the model

The general model does not include atomics, synchronization between blocks, alternative virtual mappings or BF16.
It also does not include asynchronous copies, warp collectives, tensor-core instructions or packed quantization as general operations.

Some fast paths use those features through dedicated tile machines with explicit device premises.
For example, TF32 tensor-core kernels rely on a stated premise about `mma.sync` results.
[Tensor cores and GEMM](../guides/tensor-cores.md) and the [trust boundary](trust-boundary.md) describe those paths.

## Further reading

- [Admission and refinement](admission.md): how passes use these laws.
- [Targets: A100, H100, GH200](../guides/targets.md): profile selection and device premises.
- Maintainer manual: [A100 model guide](https://github.com/ut-infraai/kcert/blob/main/docs/A100_MODEL_GUIDE.md), [minimum A100 scope](https://github.com/ut-infraai/kcert/blob/main/docs/MINIMUM_A100_MODEL.md) and [model references](https://github.com/ut-infraai/kcert/blob/main/docs/MODEL_REFERENCE.md).
- Rocq sources: [`src/spec/machine/`](https://github.com/ut-infraai/kcert/tree/main/src/spec/machine) and [`src/spec/profiles/`](https://github.com/ut-infraai/kcert/tree/main/src/spec/profiles).
