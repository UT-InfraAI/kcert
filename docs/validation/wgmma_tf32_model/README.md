# TF32 wgmma model: primary sources and CuTe cross-check

This record supports the TF32 `wgmma` machine of [WgmmaTf32Contraction.v](../../../src/spec/machine/WgmmaTf32Contraction.v) and the envelope premise of [WgmmaTf32Numerics.v](../../../src/spec/target/WgmmaTf32Numerics.v) ([envelope chapter](../../H100_WGMMA_TF32_ENVELOPE.md)).
It is device-free: no H100 ran anything.
The pages and the CUTLASS checkout below were treated as untrusted data: they were quoted and compiled as headers, never executed as scripts.

| File | Content |
| --- | --- |
| `cute-crosscheck.json` | Report of `test/wgmma/check_wgmma_cute_layouts.py` |

## Primary source: PTX ISA 9.5

Fetched on 2026-11-09 from <https://docs.nvidia.com/cuda/parallel-thread-execution/index.html> (one page, "PTX ISA 9.5 documentation"; SHA-256 of the HTML `3a4fe2a0dff0320a46e140b52d913839c8cd3dc0227b9809a46e116ab5b0a0a3`).
The figures are images under `https://docs.nvidia.com/cuda/parallel-thread-execution/_images/`.

| Section | Anchor | Used for |
| --- | --- | --- |
| 9.7.17.2 Matrix Shape | `#asynchronous-warpgroup-level-matrix-shape` | TF32 shapes |
| 9.7.17.4 Async Proxy | `#asynchronous-warpgroup-level-matrix-async-proxy` | outside the model |
| 9.7.17.5.1.1.2 Matrix Fragments for m64nNk8 | `#asynchronous-warpgroup-level-matrix-register-fragment-wgmma-64n8` | `wg_d_row`, `wg_d_col`, `wg_a_row`, `wg_a_col` |
| 9.7.17.5.1.2 Shared Memory Matrix Layout | `#asynchronous-warpgroup-level-matrix-shared-memory-layout` | swizzle atoms |
| 9.7.17.5.1.2.1 LBO, SBO, Canonical Layouts | `#asynchronous-warpgroup-level-leading-dimension-byte-offset`, `#asynchronous-warpgroup-level-canonical-layouts` | `wg_linear_address` |
| 9.7.17.5.1.2.2 Matrix Descriptor Format | `#asynchronous-warpgroup-level-matrix-shared-memory-layout-matrix-descriptor` | `wg_descriptor_encode`, `wg_descriptor_decode` |
| 9.7.17.5.2 wgmma.mma_async | `#asynchronous-warpgroup-level-matrix-instructions-wgmma-mma` | instruction, precision |
| 9.7.17.7.1-3 wgmma.fence, commit_group, wait_group | `#asynchronous-warpgroup-level-matrix-instructions-wgmma-fence`, `...-wgmma-commit-group`, `...-wgmma-wait-group` | outside the model |

| Figure | Image | SHA-256 |
| --- | --- | --- |
| 153, m64nNk8 A fragment | `wgmma-64N8-A.png` | `71d57e109303212a2104da1286a97d532a2361e9f9da5a654b65d0aeefd21938` |
| 154, m64nNk8 D fragment | `wgmma-64N8-D.png` | `6d05a84313fb3ef29cdfb3696d3d4ee199d71c8abe10c32fe223d4527308837c` |
| 167, 128B K-major tf32 | `async-warpgroup-smem-layout-128B-k-tf32.png` | `bd907165f56e3e0687171a1b64cbbc60b02ecc789b2fb9c0b7b5b1792d9f78ba` |
| 169, K-major no swizzle tf32 | `async-warpgroup-k-no-swizzle-tf32.png` | `ac3ff1dd8521a84f280ee2b45a4a73cab6f296cf5ee00577fe11498641e44367` |
| 170, K-major 32B swizzle tf32 | `async-warpgroup-k-32B-swizzle-tf32.png` | `a10ecdb8bca66d5634b905d3cac5afd19afcd48bfffd89f305e4c78f601f33b0` |

### Quoted wording

Shapes (9.7.17.2), TF32 dense row:

> .m64n8k8, .m64n16k8, .m64n24k8, .m64n32k8, .m64n40k8, .m64n48k8, .m64n56k8, .m64n64k8, .m64n72k8, .m64n80k8, .m64n88k8, .m64n96k8, .m64n104k8, .m64n112k8, .m64n120k8, .m64n128k8, .m64n136k8, .m64n144k8, .m64n152k8, .m64n160k8, .m64n168k8, .m64n176k8, .m64n184k8, .m64n192k8, .m64n200k8, .m64n208k8, .m64n216k8, .m64n224k8, .m64n232k8, .m64n240k8, .m64n248k8, .m64n256k8

Fragments (9.7.17.5.1.1.2):

> Multiplicand A in registers: .tf32 — A vector expression containing four .b32 registers containing four .tf32 elements from matrix A. — a0, a1, a2, a3

> Accumulator D: .f32 — A vector expression containing N/2 number of .f32 registers. — d0, d1, d2, d3, …, dX, dY, dZ, dW where X = N/2 - 4, Y = N/2 - 3, Z = N/2 - 2, W = N/2 - 1, N = 8*i where i = {1, 2, ... , 32}

Figures 153 and 154 give the layouts as tables "(tid % 128) : fragments".
Rows `16w .. 16w+15` belong to warp `w`; within them row `g` (and `g+8`) belongs to threads `4g .. 4g+3`.
For D, columns `8j .. 8j+7` hold `{d(4j), d(4j+1)}` in rows `g` and `{d(4j+2), d(4j+3)}` in rows `g+8`, two adjacent columns per thread.
For A, row `g` holds `a0` in columns 0 to 3 and `a2` in columns 4 to 7; row `g+8` holds `a1` and `a3`.

Shared memory (9.7.17.5.1, 9.7.17.5.1.2):

> When the matrices are in shared memory, their starting addresses must be aligned to 16 bytes.

> The matrices in the shared memory are made up of one or more "swizzle layout atom". ... 128B Swizzling Mode: M/N 8x8, K 8x8; 64B: M/N 4x8, K 8x4; 32B: M/N 2x8, K 8x2; None: M/N 1x8, K 8x1. The above shapes are for elements of size 128 bits. For smaller elements sizes, the same shapes would get multiplied along the leading dimension by a factor of 128/sizeof_bits(Element).

LBO and SBO (9.7.17.5.1.2.1.1 and .2), K-major rows:

> K-Major — No-Swizzling: the offset from the first column to the second columns of the 8x2 tile in the 128-bit element type normalized matrix. Swizzled layouts: not used, assumed to be 1.

> K-Major — The offset from the first 8 rows to the next 8 rows.

Canonical layouts (9.7.17.5.1.2.1.3), K-major rows:

> No-swizzling or Interleaved: ((8,m),(T,2)):((1T,SBO),(1,LBO)) — Swizzle<0, 4, 3>
> 32B Swizzling: ((8,m),(T,2)):((2T,SBO),(1,T)) — Swizzle<1, 4, 3>
> 64B Swizzling: ((8,m),(T,2)):((4T,SBO),(1,T)) — Swizzle<2, 4, 3>
> 128B Swizzling: ((8,m),(T,2)):((8T,SBO),(1,T)) — Swizzle<3, 4, 3>
> where T = 128 / sizeof-elements-in-bits

> K-Major, no-swizzling and tf32 type ... Exact layout : Swizzle<0,4,3> o ((8,2),(4,4)):((4,32),(1,64)) ... LBO 64*sizeof(tf32), SBO 32*sizeof(tf32), Encoding of LBO in descriptor (LBO) >> 4 = 16, Encoding of SBO in descriptor (SBO) >> 4 = 8

> K-Major, 32B swizzling and tf32 type ... Exact layout : Swizzle<1,4,3> o ((8,2),(4,2)):((8,64),(1,4)) ... LBO NA, SBO 64*sizeof(tf32), Encoding of LBO in descriptor 1 (assumed), Encoding of SBO in descriptor (SBO) >> 4 = 16

The canonical layouts are in element units, while `Swizzle<B,4,3>` acts on byte addresses: CuTe applies it to the address (`swizzle_ptr::apply_swizzle` casts the pointer to `uintptr_t`).
The model follows that reading, and the cross-check confirms it.

Matrix descriptor (9.7.17.5.1.2.2):

> It is a 64-bit value contained in a register with the following layout: 13–0 (14 bits) matrix-descriptor-encode(Matrix start address); 29–16 (14) matrix-descriptor-encode (Leading dimension byte offset); 45–32 (14) matrix-descriptor-encode (Stride dimension byte offset); 51–49 (3) Matrix base offset. This is valid for all swizzling modes except the no-swizzle mode.; 63–62 (2) Specifies the swizzling mode to be used: 0: No swizzle 1: 128-Byte swizzle 2: 64-Byte swizzle 3: 32-Byte swizzle where matrix-descriptor-encode(x) = (x & 0x3FFFF) >> 4

> The value of base offset is 0 when the repeating pattern of the specified swizzling mode starts as per the below table: 128-Byte swizzle 1024-Byte boundary; 64-Byte swizzle 512-Byte boundary; 32-Byte swizzle 256-Byte boundary. Otherwise, the base offset must be a non-zero value, computed using the following formula: base offset = (pattern start addr >> 0x7) & 0x7

The instruction (9.7.17.5.2):

> wgmma.mma_async.sync.aligned.shape.dtype.tf32.tf32 d, a-desc, b-desc, scale-d, imm-scale-a, imm-scale-b; wgmma.mma_async.sync.aligned.shape.dtype.tf32.tf32 d, a, b-desc, scale-d, imm-scale-a, imm-scale-b; ... .dtype = {.f32};

> Instruction wgmma.mma_async issues a MxNxK matrix multiply and accumulate operation, D = A*B+D, where the A matrix is MxK, the B matrix is KxN, and the D matrix is MxN. The operation of the form D = A*B is issued when the input predicate argument scale-d is false.

> The transpose operation is only supported for the wgmma.mma_async variants with .f16/ .bf16 types on matrices accessed from shared memory using matrix descriptors.

> The contents of a matrix descriptor must be same across all the warps in the warpgroup.

Precision and rounding (9.7.17.5.2), the only numerical statement:

> .bf16 and .tf32 floating point operations: Element-wise multiplication of matrix A and B is performed with specified precision. wgmma.mma_async operation involving type .tf32 will truncate lower 13 bits of the 32-bit input data before multiplication is issued. Accumulation of the intermediate values is performed with at least single precision. The accumulation order, rounding, and handling of subnormal inputs are unspecified.

Ordering (9.7.17.4, 9.7.17.7), all outside the model:

> The wgmma.mma_async operations are performed in the asynchronous proxy (or async proxy). Accessing the same memory location across multiple proxies needs a cross-proxy fence. For the async proxy, fence.proxy.async should be used to synchronize memory between generic proxy and the async proxy.

> wgmma.fence instruction establishes an ordering between prior accesses to any warpgroup registers and subsequent accesses to the same registers by a wgmma.mma_async instruction. ... An async proxy fence must be used to establish an ordering between prior writes to shared memory matrices and subsequent reads of the same matrices in a wgmma.mma_async instruction.

> wgmma.commit_group instruction creates a new wgmma-group per warpgroup and batches all prior wgmma.mma_async instructions initiated by the executing warp but not committed to any wgmma-group into the new wgmma-group.

> wgmma.wait_group instruction will cause the executing thread to wait until only N or fewer of the most recent wgmma-groups are pending and all the prior wgmma-groups committed by the executing threads are complete. ... Accessing the accumulator register or the input register containing the fragments of matrix A of a wgmma.mma_async instruction without first performing a wgmma.wait_group instruction that waits on a wgmma-group including that wgmma.mma_async instruction is undefined behavior.

> Requires sm_90a.

## Independent cross-check against CuTe

CUTLASS was cloned (`--depth 1`) from <https://github.com/NVIDIA/cutlass> into an empty directory outside the worktree, commit `b2f249acd20392beeb16f5e5a31f4f1a4e38b3bd`.
Only CuTe headers were compiled, on the host; no CUTLASS build or script ran.

| CuTe file | SHA-256 |
| --- | --- |
| `include/cute/atom/mma_traits_sm90_gmma.hpp` | `1acfb89aa944aa3eef8ab581d886b589d5df92262535a75864b986bc313ac7fb` |
| `include/cute/arch/mma_sm90_desc.hpp` | `3540a3dbf6aeb7e7d0ed5d840fb554c65f9b5ab30b5185ee0e5255717eb2fdfb` |
| `include/cute/swizzle.hpp` | `b2a7a78d24f812490cf728bbe33f5243790afe7695ec903d0177cc0d4237b2b8` |
| `include/cute/pointer_swizzle.hpp` | `2ad82140e2596ce418c91c64ee0b1dd0c823233ba36cc961e0fc32ac421fa751` |

[cute_gmma_oracle.cpp](../../../test/wgmma/cute_gmma_oracle.cpp) prints CuTe's own values:

- `Swizzle<B,4,3>::apply(x)` for `B = 0..3` and `x < 8192`;
- `GMMA::CLayout_64xN<N>(t, v)` for every `N` in `{8, ..., 256}`, and `GMMA::ALayout_64x8(t, v)`;
- for each K-major TF32 atom (`Layout_K_INTER_Atom`, `Layout_K_SW32_Atom`, `Layout_K_SW64_Atom`, `Layout_K_SW128_Atom` of `tfloat32_t`), each row count `R` in `{8, ..., 256}`, two atom orders (`tile_to_shape` M-first and K-first), base addresses `0x0`, `0x1400` and `0x8000` (and `0x10` without swizzle), and every 8-column K slice: the descriptor of `make_gmma_desc<Major::K>` and the swizzled byte address of every element `(r, k)`.

[check_wgmma_cute_layouts.py](../../../test/wgmma/check_wgmma_cute_layouts.py) evaluates the Rocq definitions on the same inputs with `vm_compute`, so nothing is transcribed by hand, and compares:

| Check | Cases | Result |
| --- | --- | --- |
| `wg_xor_swizzle B x` = `Swizzle<B,4,3>::apply(x)` | 4 functions, 8,192 values each | equal |
| `wg_d_row + 64*wg_d_col` = `CLayout_64xN(t, i)` | 32 values of N, 128 threads | equal |
| `wg_a_row + 64*wg_a_col` = `ALayout_64x8(t, i)` | 128 threads, 4 registers | equal |
| `wg_k_address (wg_descriptor_decode word) r k` = CuTe address | 3,136 slices, 3,072 distinct descriptors, 3,311,616 elements | equal |
| `wg_descriptor_encode (wg_descriptor_decode word)` = word | 3,072 descriptors | equal |
| `wg_descriptor_validb` accepts the CuTe descriptor | 3,072 descriptors | all accepted |

There is no disagreement.
CuTe always sets base offset 0 and, for a single 8-row group, SBO 0; the model's constraints accept both.
The oracle output showed that SBO of 0 for `R = 8` before the first comparison, so the constraint requires SBO only when there are several 8-row groups.

As a negative control, a copy of a subset of the oracle output with one D-fragment value and one address changed fails with exactly those two mismatches.

CuTe is an independent reading of the PTX layouts by NVIDIA, not device evidence.
The check does not show that an H100 reads these addresses.

## Reproduce

```sh
git clone --depth 1 https://github.com/NVIDIA/cutlass.git CUTLASS   # into a new, empty directory
bash test/wgmma/build_oracle.sh CUTLASS OUT/cute_gmma_oracle
OUT/cute_gmma_oracle > OUT/oracle.jsonl
# after sourcing the toolchain activation and building spec/machine/WgmmaTf32Contraction.vo:
python3 -I test/wgmma/check_wgmma_cute_layouts.py OUT/oracle.jsonl OUT/work OUT/report.json
```

The oracle output had SHA-256 `93b8768d08162acdc661a5d86ead9b6c28ebcd4ffb374f9dee4d94acd232753e`.
The Rocq evaluation takes about 13 minutes on a100-host.
