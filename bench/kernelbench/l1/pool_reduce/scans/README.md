# KernelBench FP32 row scans: cumprod, reverse, exclusive and masked cumsum

This package tracks [issue #309](https://github.com/ut-infraai/kcert/issues/309) in wave 3 of [campaign #264](https://github.com/ut-infraai/kcert/issues/264). It builds on the cumsum study ([#270](https://github.com/ut-infraai/kcert/issues/270), [package](../cumsum/README.md)) and its registered pass `loop.stage_row_scans` ([#280](https://github.com/ut-infraai/kcert/issues/280)).

## Workloads

All four models scan each row of an FP32 `[32768, 32768]` `torch.rand` input along dimension 1 (4 GiB in, 4 GiB out). The files are pinned from [KernelBench 423217d9](https://github.com/ScalingIntelligence/KernelBench/tree/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level1); the evaluator criterion is `torch.allclose(atol=rtol=1e-4, equal_nan=False)`.

| Level 1 | Upstream file and SHA-256 | Exact expression |
| --- | --- | --- |
| #90 | `90_cumprod.py` `17408793b4846d75bef22fff5c2a16c7d836409eabc0476c8060f75183a64665` | `torch.cumprod(x, dim=1)` |
| #91 | `91_cumsum_reverse.py` `170f4bb30f01abdec9b149d78a816e66bdc93967253ade8244dca1b8372038fd` | `torch.cumsum(x.flip(1), dim=1).flip(1)` |
| #92 | `92_cumsum_exclusive.py` `ec1551c196130f5d7fae707f0750016c35b988e76aa3f1657da4347f463ced86` | `torch.cat((torch.zeros_like(x.select(1, 0).unsqueeze(1)), torch.cumsum(x.narrow(1, 0, x.size(1)-1), dim=1)), dim=1)` |
| #93 | `93_masked_cumsum.py` `8b1591c5c8242968acc0677a4a1308b7a704534724782c3858b4cb0b10828769` | `torch.cumsum(x * mask, dim=1)`, `mask = torch.randint(0, 2, x.shape).bool()` |

The MIT license and evaluator are the same files as in the cumsum package. [problems.json](problems.json) records every identity.

## Sources and numerical contracts

[workload.py](workload.py) generates each source, contract and witness for any capacity; [fixtures/](fixtures/) holds the `3 x 5` instances. Every source is ordinary rank-one MLIR with a row loop over `[0, %rows)` and a carried column loop over the constant row length, and every trace is a strict FP32 scan: one rounded operation per element in a fixed column order, no reassociation, no fast math. No numerical policy is used.

- **cumprod (#90):** `%next = arith.mulf %acc, %x` from a `1.0` carry, columns in increasing order. `1.0 * x` keeps every finite bit pattern. Products of `[0, 1)` values underflow: in 4000 sampled rows a partial product falls to subnormals after a median of 87 columns (55 to 119) and to `+0.0` after a median of 104 (63 to 142), so almost all of the original-shape output is `+0.0`. The scan keeps IEEE subnormals (no flush to zero, `--fmad=false`); overflow (to `inf`) is impossible for `[0, 1)` inputs and follows IEEE rounding otherwise.
- **reverse (#91):** `arith.addf` from a `-0.0` carry, visiting column `C-1-c` at step `c`. Public admission has no index-subtraction rule, so the source computes the column as `((c+1)*(C-1)) mod C`, which equals `C-1-c` for `0 <= c < C`.
- **exclusive (#92):** the column body stores the carry, then adds the element: column 0 is `+0.0` (the carry starts at `+0.0`, as `zeros_like` does) and column `j` holds `x[0] + ... + x[j-1]` in order. The last column's element is read but does not reach any output. The first sum is `+0.0 + x[0]`, which differs from `x[0]` only when `x[0]` is `-0.0`; `torch.rand` cannot produce it and `allclose` does not distinguish zero signs.
- **masked (#93):** the mask is passed as the bool tensor's own storage, one byte (`0` or `1`) per element, readonly and fully initialized. The source reads that storage as little-endian 32-bit words (`%mask: memref<N/4xi32>`, the fourth argument, alignment 4): element `index` takes word `index / 4` and byte `index % 4`, through `(word >> 8*(index % 4)) & 255`. PyTorch computes `x * mask` by promoting the bool to FP32 (`True` to `1.0`, `False` to `0.0`) and multiplying: `x * 1.0 = x` (NaN stays NaN), `x * 0.0` is a zero with the sign of `x`, and `inf * 0.0` or `NaN * 0.0` is NaN. The source does exactly this: `%w = arith.uitofp %byte : i32 to f32`, `%y = arith.mulf %x, %w`, then `arith.addf %acc, %y` from a `-0.0` carry. Its small shapes have row lengths that are multiples of 4 (`3x4`, `2x8`, `1x12`).

run.py checks every source on 126 to 170 complete small callers (shapes `3x5`, `2x1`, `1x7`; active rows 0, 1, all but one and all; 14 value families plus cumprod underflow, growth and `0*inf` families, and per-case masks for masked). Original and candidate modeled execution match the independent NumPy oracle on every initialized input, output and guard byte, and every schedule passes fresh replay.

## Admission by `loop.stage_row_scans`

At small shape (`3x64`, `[2,1]`) on the starting compiler (`af174825`):

| Variant | Result |
| --- | --- |
| cumprod | admitted as-is: the pass already accepts any FP32 binary operation and initial constant |
| exclusive | refused, `unproved-premise`: the column body stores before the operation |
| reverse | refused at intake with `subi` (`no-instruction-admission-rule`); with the remainder form, refused by the pass, `unproved-premise` |
| masked | refused, `unproved-premise`: the column body loads a second buffer and multiplies (as a byte view `memref<Nxi8>` and as the word view above) |

All three refusals are lifted on this branch (below). The final compiler admits masked scans with `chunks % 4 = 0`, for example `[8,4]`.

## Compiler change: exclusive, reverse and masked row scans

The registered pass (same name, same parameters) now also accepts three more canonical serial row scans, each with an exact, order-preserving refinement and 0 axioms (`forms/row_scan_stage/`, announced on [#264](https://github.com/ut-infraai/kcert/issues/264#issuecomment-6389706724)):

- **exclusive** (`shape_exclusive`): the source stores the carry before the operation; the staged owner scan stores the carry to each tile cell. Stored values are `scan_raw` at `stored_count`, which is `k` for exclusive and `k+1` for inclusive scans.
- **reverse** (`shape_reverse`): the source's column body first computes the mirrored column. The staged candidate keeps the tile in scan order and loads and stores mirrored positions: the chunk column is `(C-1-32k) - lane`, and the prefetch and copy-out indices step down with `arith.subi`. The scans fold the elements at `mirror g`, and every output word is related through the row mirror. The pass now also requires `C*C < 2^62`.
- **masked** (`shape_masked`, announced on [#264](https://github.com/ut-infraai/kcert/issues/264#issuecomment-6396878481)): a forward scan whose element is `x * uitofp((word >> 8*(i%4)) & 255)`, with the mask read from a `memref<N/4xi32>` word view. The pass requires `chunks % 4 = 0`. Each lane loads one mask word (an `i32` load plus `bitcast`) per four chunks and prefetches it like the input words. The copy phase stores the words in a second FP32 workgroup tile, `8K+1` words per row. Inside its scan, the row owner extracts the byte with the source's own instructions, then applies `uitofp` and `mulf`. The candidate performs exactly the source's ordered operation sequence. Race freedom between a block's two tiles comes from `allocations_disjoint` of the invocation memory.

Inclusive emission is unchanged. The local test test_row_scan_staging.py now covers cumprod, exclusive, reverse and masked scans (`3x128` with `[2,4]` and `5x256` with `[8,8]`) against their ordered scans. It also checks that a masked scan whose chunk count is not a multiple of 4 is refused. Unmasked candidates are unchanged except for one SSA name: the tile is now `%v2000`, because `%v3` became the mask parameter. With that renaming, the full-shape `staged_p8k2` emissions for cumprod, reverse and exclusive are byte-identical to the retained ones.

## Original-shape results

Registered schedule `staged_p8k2`: `loop.stage_row_scans` at site 4, 8 rows per 32-lane workgroup, 2 chunks (64 columns) per tile. 72 registers (89 for reverse), 2080 static shared bytes, no local memory. Timing is the cumsum protocol: actual pinned models (eager and warmed `torch.compile(fullgraph=True)`) on the same resident input, 3 rounds x 20 randomized interleaved samples per operation, 5 warmups per round, device events around one call. Buffers sit behind 4096-byte guards on page-aligned payloads.

| Variant | seed | KDSL `staged_p8k2` | eager | `torch.compile` | vs faster baseline |
| --- | --- | ---: | ---: | ---: | ---: |
| cumprod | 20261024 | **5.4825** | 9.1535 | 5.7677 | 1.052x |
| cumprod | 731 | **5.4733** | 9.1566 | 5.8286 | 1.065x |
| reverse | 20261024 | **5.4804** | 21.0253 | 12.9500 | 2.363x |
| reverse | 731 | **5.4840** | 21.0545 | 12.8988 | 2.352x |
| exclusive | 20261024 | **5.5173** | 22.6995 | 6.1394 | 1.113x |
| exclusive | 731 | **5.4866** | 22.7154 | 6.1174 | 1.115x |

Milliseconds, device-event medians. Every registered output is bitwise the independent host NumPy strict-order oracle (and the registered serial schedule) at full shape, at 0 rows and at 77 rows; meets the pinned criterion against eager; and leaves every input byte, both guards and every inactive output byte unchanged.

## Masked cumsum: registered `staged_p8k4`

The natural staged form prefetches `x * uitofp(mask)` per lane and column. As explicitly unverified `ManualExperiment` prototypes it ties `torch.compile` at best (`p8k8` 6.637 ms vs 6.647 ms; `p4k4` 6.669 ms; `p8k2` 8.682 ms): each lane's one-byte mask load moves only 32 bytes per warp request.

Staging the mask as 32-bit words wins. The prototype `f8k4` measured 6.224 ms vs 6.604 ms. Variants that read the mask word from global memory inside the scan (6.83 ms) or keep the words in the main tile (6.48 ms) are slower. The compiler change above registers this design. The registered plan is `staged_p8k4`: `loop.stage_row_scans` at site 4 with `[8,4]`, so 8 rows per workgroup and 128 columns per tile. It uses 96 registers, 5184 static shared bytes (two tiles) and no local memory. A no-oracle screen of the registered plans gave `p8k4` 6.224 ms, `p8k8` 6.396 ms and `p16k4` 6.322 ms, against `torch.compile` 6.548 ms. Timing follows the protocol above.

| Variant | seed | KDSL `staged_p8k4` | eager | `torch.compile` | vs faster baseline |
| --- | --- | ---: | ---: | ---: | ---: |
| masked | 20261024 | **6.2346** | 16.4741 | 6.4343 | 1.032x |
| masked | 731 | **6.2490** | 16.4618 | 6.3488 | 1.016x |

These are milliseconds as device-event medians. The standard deviations are 0.036 and 0.058 ms for KDSL, and 0.131 and 0.061 ms for `torch.compile`. The full-shape mask is one `torch.randint(0, 2).bool()` byte per element, generated on the device. At full shape, at 0 rows and at 77 rows, the registered output (and the registered serial schedule) is bitwise identical to the host NumPy strict-order oracle, which applies `x * float(mask)` and then the ordered sum. It also meets the pinned criterion against eager. It leaves every input byte, every mask byte, both guards and every inactive output byte unchanged. The modeled checks pass for `staged_p8k4` (`3x128`, `9x256`), `staged_p8k8` (`3x256`, `9x256`) and `staged_p16k4` (`3x128`, `17x128`), each on 56 complete callers with fresh replay.

I ran sanitize.py on `staged_p8k4` at `37x256` under Compute Sanitizer memcheck, racecheck and synccheck: 0 errors and 0 hazards. It covers 12 native callers: three value families (uniform, mixed and special values) times 0, 1, 18 and 37 active rows, all with one random 0/1 mask. Every finite output is bitwise equal to the NumPy ordered scan, and every input, mask, guard and inactive output byte is unchanged.

## Files

| File | Purpose |
| --- | --- |
| `workload.py` | Source/contract/witness generators, small callers, NumPy ordered-scan oracles, `problems.json` |
| `schedule.py` | Registered serial and staged plans |
| `run.py` | Modeled checks of every initialized byte, fresh replay, optional native checks |
| `replay.py` | Fresh-process reconstruction from source and replay record |
| `manual.py` | Explicitly unverified staged prototypes (`experimental-unverified`) |
| `experiment.py` | Original-shape on-device generation, independent oracle, complete validation, matched timing |
| `sanitize.py` | Small native callers of registered candidates for Compute Sanitizer |
| `evidence/` | Retained small records |

## Reproduce

Activate the toolchain and build the proofs and both public compilers ([reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md)). Every native phase takes `/tmp/kcert-gpu.lock`.

```sh
python3 bench/problems/kernelbench_scans/run.py --variant reverse --plan staged_p8k2 --output outputs/scans-309/reverse
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_scans/run.py --variant reverse --plan staged_p8k2 --native --output outputs/scans-309/reverse-native
CUDA_VISIBLE_DEVICES=1 <torch-python> bench/problems/kernelbench_scans/experiment.py --variant reverse \
  --output outputs/scans-309/full --plans staged_p8k2 --untimed-plans serial --prototypes p8k2 --seed 20261024 --label seed20261024
CUDA_VISIBLE_DEVICES=1 <torch-python> bench/problems/kernelbench_scans/experiment.py --variant masked \
  --output outputs/scans-309/full --plans staged_p8k4 --untimed-plans serial --seed 20261024 --label seed20261024
```

The full-shape experiment needs about 28 GB of device memory and never writes the input to disk.
