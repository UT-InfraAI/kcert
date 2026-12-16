# Phase 3A Validation: Phase-Separated Atomics & Hopper TMA Reduce

This directory archives hardware validation artifacts corresponding to:

- `src/spec/machine/AtomicReduction.v` + `src/analyses/staged/AtomicReductionTheory.v` —
  standalone word-level phase-separated atomic reduction epoch spec and derived
  theory (100% zero-axiom, `Closed under the global context`): bitwise-exact
  integer permutation invariance (`atomic_int_reduction_perm_invariant`), signed
  non-overflow exact summation (`atomic_add_s32_exact_no_overflow`), and
  phase-separation determinism (`phase_separated_reduction_deterministic`).
- `src/analyses/numerics/AtomicFloatReduction.v` — audited Flocq IEEE 754
  binary32 order-independent Higham error envelope
  (`atomic_add_f32_order_independent_bound`, `atomic_add_f32_two_orders_diff`,
  `atomic_add_f32_bounded_summands`).
- `src/spec/target/PtxAtomics.v` + `src/analyses/staged/PtxAtomicsTheory.v` —
  PTX `atom.global` / `atom.shared` (`sm_80` / `sm_90a`) and Hopper TMA Reduce
  (`cp.reduce.async.bulk.tensor.*.global.shared::cta.{add,min,max}.tile.bulk_group`,
  `sm_90a` only, `.bulk_group` completion, `1..256` box extents, `CUtensorMap`
  dtype encoding) instruction contracts, hardware conformance premises, and
  derived conformance bridges (`ptx_atom_global_conforms`,
  `ptx_atom_shared_conforms`, `ptx_tma_reduce_conforms`).
- `src/analyses/staged/AtomicReduceProtocol.v` — decidable phase-separated
  atomic & TMA reduce protocol checker enforcing shared-memory reuse safety
  via `cp.async.bulk.wait_group.read 0` vs global drain via
  `cp.async.bulk.wait_group 0`, TMA box/footprint/alignment checks, and
  universal soundness (`atomic_reduce_protocol_sound`).

## 1. Live A100 Litmus (`a100_atomics_litmus.cu` / `a100_atomics_litmus.json`)

Executed live on NVIDIA A100 80GB PCIe (compute capability `8.0`, CUDA 13.0)
compiled with `nvcc -arch=sm_80 -O3 --fmad=false`. Configuration: 64 CTAs x 256
threads = 16,384 threads contending on 64 slots (256 concurrent updates/slot)
with per-thread arrival jitter across 8 randomized trials.

### Positive Tests

| PTX Operation | Checks | Mismatches / Violations | Notes |
| --- | ---: | ---: | --- |
| `atom.global.add.s32` | 512 | 0 | Exact bitwise match vs `int64` reference; max `|init| + sum |u_i| = 69,171,751 <= 2^31 - 1` |
| `atom.global.min.s32` | 512 | 0 | Exact bitwise match across randomized arrival orders |
| `atom.global.max.s32` | 512 | 0 | Exact bitwise match across randomized arrival orders |
| `atom.global.add.u32` | 512 | 0 | Exact bitwise match mod `2^32` (multiple wraparounds) |
| `atom.global.min.u32` | 512 | 0 | Exact bitwise match across randomized arrival orders |
| `atom.global.max.u32` | 512 | 0 | Exact bitwise match across randomized arrival orders |
| `atom.shared.add.s32` | 8,192 | 0 | Multi-warp CTA contention + closing `bar.sync` |
| `atom.global.add.f32` | 512 | 0 | 0 non-finite, 0 envelope violations; 37/64 slots exhibited arrival-order bit variance across trials; max observed error `1.1328e-01` vs proved Flocq envelope `3.221e+00..5.531e+00` (`max ratio = 2.36%`) |

### Live Failing Negative Controls

| Negative Control | Violated Premise | Observed Live A100 Result |
| --- | --- | --- |
| `unfenced_read_during_active_epoch` | `reduction_region_disjoint` / missing closing grid fence | 512/512 unfenced reads stale/torn (`min = 0`, `max = 37` vs exact post-fence total `30,720`; all 64/64 post-kernel slots exact) |
| `signed_overflow_guard_violated` | `|init| + sum |u_i| <= 2^31 - 1` | Exact `int64` sum `2,256,000,000` wrapped to GPU `int32` `-2,038,967,296` |
| `incompatible_op_mixing` | Single operator per reduction region (`add.s32` + `max.s32`) | 64/64 slots non-deterministic across 16 trials (up to 5 distinct outcomes/slot) |

## 2. Hopper GH200 TMA Reduce Litmus (`gh200_tma_reduce_litmus.cu` / `gh200_tma_reduce_litmus.json`)

Self-contained CUDA Driver API + inline PTX (`sm_90a`) harness targeting NVIDIA
GH200 120GB (compute capability `9.0`):

- `kern_tma_reduce_2d_s32`: `fence.proxy.async.shared::cta` +
  `cp.reduce.async.bulk.tensor.2d.global.shared::cta.add.tile.bulk_group` +
  `cp.async.bulk.commit_group` + `cp.async.bulk.wait_group.read 0` +
  `cp.async.bulk.wait_group 0`, covering both interior multi-CTA contention and
  out-of-bounds tensor clipping.
- `kern_tma_reduce_2d_f32`: same protocol on `CU_TENSOR_MAP_DATA_TYPE_FLOAT32`
  across 4 repeated trials with high-dynamic-range exact dyadic summands
  (`+-[2^19, ~1.5*2^19]` on first/last epochs canceling mathematically, odd
  multiples of `2^-8` on intermediate epochs) so binary32 rounding and CTA
  arrival-order variance are actively exercised while the host `double`
  reference remains mathematically exact and every result is checked against
  the proved Flocq Higham envelope.
- `kern_tma_reduce_2d_s32_neg_nowait`: negative control intentionally omitting
  `cp.async.bulk.wait_group.read 0` and `cp.async.bulk.wait_group 0` while
  immediately overwriting shared memory.

### Live GH200 (`sm_90a`) Results (`gh200_tma_reduce_litmus.json`)

Executed live on NVIDIA GH200 120GB (compute capability `9.0`, CUDA 12.5):
- `tma_reduce_2d_add_s32`: `0` in-bounds mismatches, `0` clipped/untouched mismatches.
- `tma_reduce_2d_add_f32` (`4` trials, widened `+/- 2^19` + odd `2^-8` summands): **`320` elements with genuine nonzero binary32 rounding error**, `0` non-finite outputs, **`0` Flocq envelope violations** (`max_observed_abs_error = 4.297e-01`, `max_error_to_envelope_ratio = 1.610e-03`), `0` untouched mismatches.
- `omit_wait_group_0_and_read_0` negative control: **256 / 256** tile elements corrupted (clean expected total `512`), directly confirming the shared-memory overwrite race blocked by `AtomicReduceProtocol.v`.

### Local `sm_90a` PTX & `ptxas` Verification

```bash
nvcc -arch=sm_90a -ptx -O3 --fmad=false gh200_tma_reduce_litmus.cu -o /tmp/gh200_tma_reduce_litmus.ptx
ptxas -arch=sm_90a -O3 --fmad=false -v /tmp/gh200_tma_reduce_litmus.ptx -o /tmp/gh200_tma_reduce_litmus.cubin
nvcc -arch=sm_90a -O3 --fmad=false gh200_tma_reduce_litmus.cu -lcuda -o /tmp/gh200_tma_reduce_litmus
```

- `nvcc -arch=sm_90a -ptx --fmad=false`: **0 errors, 0 warnings**
- `ptxas -arch=sm_90a -O3 --fmad=false`: **0 errors, 0 `(C7515)` warnings**,
  0 bytes stack/spill, 12–16 registers, 1,024 bytes shared memory across all 3 kernels
- Full `sm_90a` link (`-lcuda`): **0 errors, 0 warnings**
