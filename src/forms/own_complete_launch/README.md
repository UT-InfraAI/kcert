`source.own_complete_launch/v1` gives existing owned-stage consumers an exact
bridge from an admitted complete launch. It takes no sites, integers or strings.
The selected decoded kernel, source bytes, launch shape, complete participant
list, argument ABI and caller schema stay identical. The actual invocation and
complete caller result are equal, including empty work and arbitrary caller
allocations. The existing source phase certificate supplies termination and
safety; no additional numerical assumption is introduced.

The pass refuses an explicit participant plan (including the initial serial
stage), dynamic scratch, pre-existing attributions, an already owned stage or
extra parameters. The owned preparation must independently decode and check the
same source and selector. [CompleteOwnedSource.v](../../framework/CompleteOwnedSource.v)
binds both decoded kernels and their actual preparation/results; the
[registered constructor](Extension.v) returns an exact execution step.

After `loop.map_output_folds`, this bridge permits the existing
[`memory.readonly_cache`](../readonly_cache/README.md) consumer on an ordinary
ordered FP32 dot source. FMA and separate multiply/add remain distinct traces.
The cache now accepts a matched FP32 global view/load/result as well as its
original I32 case. Four-byte raw copies retain all 32 storage bits; the new
[FP32 transport law](../../analyses/cache/ReadonlyCacheFloating.v) derives value
equality from the existing actual source-read/copy/publication proof. The native
printer uses the selected element type for scratch, copies, guarded loads and
yields. Its current whole-view cache budget remains 48 KiB.

Validation covers 72 complete source callers across two independent arithmetic
consumers, parser acceptance, fresh registry replay and refusal cases. Sixteen
native complete-allocation checks cover tails, empty work, readonly aliases,
exact allocations, rounding and four-byte-only alignment. Both memcheck and
synccheck report zero errors. Three independent pure-transport callers check
all payload bits for NaNs, infinities, subnormals and signed zero, including
native execution. Four existing I32 cache public tests also pass. The pinned original GEMM source
also admits the bridge with byte-identical emission; its oversized whole-view
cache proposal is refused at application.

Reproduce from this checkout with its own proof/extraction build:

```sh
. <toolchain>/hosts/a100-host/activate
make -j4 proof
python3 extract/build_public.py --backend native --destination outputs/cache-bridge/compiler
python3 test/owned_fp32_cache_source.py --executable outputs/cache-bridge/compiler/public-native/source_core --output outputs/cache-bridge/source
python3 test/owned_fp32_cache_transport.py --executable outputs/cache-bridge/compiler/public-native/source_core --output outputs/cache-bridge/transport
python3 test/owned_fp32_cache_full_boundary.py --executable outputs/cache-bridge/compiler/public-native/source_core --output outputs/cache-bridge/original-boundary
CUDA_VISIBLE_DEVICES=1 python3 test/owned_fp32_cache_native.py --executable outputs/cache-bridge/compiler/public-native/source_core --output outputs/cache-bridge/native
CUDA_VISIBLE_DEVICES=1 python3 test/owned_fp32_cache_transport.py --executable outputs/cache-bridge/compiler/public-native/source_core --output outputs/cache-bridge/transport-native --native
```

The native runners acquire the configured GPU timing lock (e.g. `KCERT_BENCH_LOCK`) for every native
build inspection, allocation and validation phase. Use the toolchain's writable
`TMPDIR` and a Python environment with Torch for native runs. The sanitizer runs
use these same runners under `compute-sanitizer --target-processes all` with
`--tool memcheck` or `--tool synccheck` and a nonzero `--error-exitcode`.

This is an incremental #252 capability, with no new GEMM speed claim. Original
GEMM inputs exceed the whole-view cache budget. A complete registered tiled
operator still needs source-bound private carry fusion and bounded K-window
copy/publication/reuse. Its original M=8205, N=5921, K=2949 and ordered FP32 FMA
contract remain fixed. The latest registered serial-tile measurements are
177–181 ms against matched PyTorch around 16 ms; this bridge alone does not
complete the optimization.

Hash-bound checkpoint evidence records this checkout’s
source identity `66af3bc6582e074bac4ae7ed067ab2e320765c665072b5a2539c6596d3593eaf`
and executable SHA256 `dd2f46d31f70009b2636a2e362fb54f8ca0f442b06e46eb7a846dca19d7df525`.
The combined strict audit covers 12,629 closed declarations, in addition to the
10 supplemental division checks and the reviewed numerical dependency audit.
