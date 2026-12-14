# Python API and CLI

This page is the reference for the KCert Python client (`kcert.Session`), native build and launch (`kcert.launch`), and the `kcert` CLI.
For a guided example, read the [quickstart](../get-started/quickstart.md) first.
For multi-stage `kcert.program/v1` pipelines, graph rewrites, and subgraph lowerings, see [Pipeline Session API](pipeline-session.md) and [`docs/API_STABILITY.md`](https://github.com/ut-infraai/kcert/blob/main/docs/API_STABILITY.md).

## Before you start

Install a prebuilt wheel (`pip install ...`) or build the extracted compiler once from the repository root:

```sh
make proof
python3 src/extract/build_public.py
```

This writes the compiler executable to `outputs/public/source_core` (or `outputs/public-native/source_core` with `--backend native`).
`kcert.Session` locates `source_core` automatically (preferring `KCERT_SOURCE_CORE`, then the wheel's bundled `kcert/_bin/source_core`, then `outputs/public-native/source_core`, then `outputs/public/source_core`).
When running from a source checkout without installing the package, run Python with `PYTHONPATH=.`.

## Import

```python
from kcert import (
    BuildReceipt,
    InternalError,
    LaunchShape,
    Rejected,
    Session,
    StageInfo,
    discover_subgraphs,
)
```

| Name | Kind | Purpose |
| --- | --- | --- |
| `Session` | class | Immutable verified compilation session for single-kernel and multi-stage pipelines |
| `BuildReceipt` | frozen dataclass | Receipt returned by `Session.build()`, pointing to `manifest.json` |
| `StageInfo` | frozen dataclass | Read-only summary of one stage (`id`, `symbol`, `state`, `policy`, `reads`, `writes`, `dead`, `launch`, `stage_identity`) |
| `LaunchShape` | frozen dataclass | Launch geometry (`grid`, `block`, `dynamic_smem`) |
| `Rejected` | exception, subclass of `ValueError` | The verified core refused a request (`.code` and `.diagnostic`) |
| `InternalError` | exception, subclass of `RuntimeError` | The compiler failed internally; never a refusal (`.exception`) |
| `discover_subgraphs` | function | Untrusted placement hints for K→M subgraph lowerings |

## Create a session

```python
Session(
    mlir,
    contract,
    *,
    witness=None,
    target="h100@v0",
    device="cuda:0",
    allowed_policies=("exact",),
    executable=DEFAULT_CORE,
    pins=DEFAULT_PINS,
    request_timeout=60.0,
    cache_capacity=None,
)
```

| Argument | Meaning |
| --- | --- |
| `mlir` | Source MLIR text (`bytes`, `str`, or `Path`): either a `kcert.program/v1` pipeline module or a standalone `func.func` / `gpu.func` module |
| `contract` | Decoded JSON `dict` or `Path` to a [caller contract](../concepts/contracts.md) (`kcert.program-contract/v1` or legacy `kcert.source-contract/v1`/`v2`) |
| `witness` | Optional concrete caller (`dict` or `Path`). When `None`, KCert synthesizes a valid witness |
| `target` | [Target profile](../guides/targets.md): `"h100@v0"` (default) or `"a100@v0"` |
| `device` | Symbolic label for modeled work or CUDA device label for native work |
| `allowed_policies` | Tuple of permitted numerical policies (default `("exact",)`). See [numerical correctness](../concepts/numerics.md) |
| `executable` | Path to the extracted `source_core` binary |
| `pins` | Toolchain pins file (default from `KCERT_TOOLCHAIN_PINS`, otherwise `docs/toolchain_pins.json`) |
| `request_timeout` | Positive finite seconds for each worker request |
| `cache_capacity` | Optional LRU cache capacity override for the persistent worker |

The constructor parses and normalizes the source with the pinned MLIR tools and admits it through the sealed worker: the compiler must prove complete, valid execution for **every** caller that the contract permits.
If admission fails, the constructor raises `Rejected`.

## Session views and properties

| Member | Contents |
| --- | --- |
| `target` | Target profile string (`"a100@v0"` or `"h100@v0"`) |
| `problem_identity` | SHA-256 identity of the admitted problem |
| `candidate_identity` | SHA-256 identity of the current candidate across all stages |
| `compiler_sha256` | SHA-256 of the active `source_core` executable |
| `pins_sha256` | SHA-256 of the active `toolchain_pins.json` |
| `generation` | Integer generation counter (`0` on admission, incremented by each transform) |
| `stages()` | `tuple[StageInfo, ...]` describing all stages |
| `labels(stage)` | Read-only map of `{kcert.id = "..."}` labels to instruction paths in `stage` |
| `mlir(stage=None)` | Pretty-printed program or stage MLIR |
| `summary()` | `kcert.session-summary/v1` dictionary with public relation, stage policies, and device premises |
| `registry()` | Registered passes, graph rewrites, expansion families, subgraph lowerings, and target profiles |
| `stage_description(stage)` | Checked compiler metadata for one stage |

## Operations

Every transform returns a **new immutable `Session`** and leaves the parent session unchanged.

| Operation | Result |
| --- | --- |
| `reorder(first, second)` | Swap two non-conflicting stages |
| `prune_dead(stages=None)` | Remove dead stages whose writes are unobserved |
| `drop_param(buffer, ...)` | Remove an unused internal buffer parameter from stages |
| `fuse(stages, *, via="same_index", name=None, mode=None, candidate=None, **params)` | Fuse serial stages (`same_index`, `horizontal`, or `inline_producer`) |
| `expand(stage, *, via, names=None, policy=None, through=None, **params)` | 1→K certified source expansion (`split_k`, `nhwc_layout`, `bn_split_stats`, `winograd_f2x2`, `space_to_depth`, `pack_phase_weights`, ...) |
| `lower(target, pass_or_family, *, at=None, names=None, policy=None, **params)` | Apply a 1→1 stage pass or K→M certified subgraph lowering |
| `validate_caller(caller)` | `True` if `caller` satisfies the contract |
| `execute(caller, *, original=False)` | Modeled observation of the current candidate (`original=False`) or generation-0 source (`original=True`) |
| `output_budgets(stage, caller)` | Checked numerical error budgets for a concrete stage-entry caller |
| `emit_one(stage, *, argument_metadata="contract-facts", min_blocks_per_sm=None)` | Emitted MLIR `bytes` for one stage (refuses any unverified assurance label) |
| `emit(*, argument_metadata="contract-facts", min_blocks_per_sm=None)` | `dict[str, bytes]` of emitted MLIR for every stage |
| `emission_assurance(stage, ...)` | Verified emitter assurance dictionary (`label`, `theorem`) |
| `recipe()` | Self-contained `kcert.recipe/v1` dictionary |
| `Session.replay(mlir, contract, recipe, ...)` | Re-checks the source and every recorded step, returning a reproduced `Session` |
| `build(out_dir, *, cache_dir=None, allow_serial=False, argument_metadata="contract-facts", min_blocks_per_sm=None)` | Writes stage `.mlir` artifacts and `manifest.json` (`BuildReceipt`) |

```python
s1 = s0.lower("increment", "integer.add.swap", at=[3, 1])
s2 = s1.lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
s3 = s2.lower("increment", "loop.vectorize", at=[10], width=4)
mlir = s3.emit_one("increment")
recipe = s3.recipe()
replayed = Session.replay(source, contract, recipe, witness=witness, device="docs-a100-test")
```

The [pass catalogue](passes.md) lists every pass with its sites and parameters.

### Modeled execution

`execute(caller)` and `execute(caller, original=True)` run the Rocq-extracted evaluator on one concrete caller.
They have bounded evaluator and observation limits and return a dictionary with `"allocations"` (public allocations) and `"all_allocations"`.
Use native execution for benchmark-scale inputs.

### Emission recipes

`argument_metadata` selects how emitted kernels state proved contract facts to LLVM:

| Recipe | Effect |
| --- | --- |
| `contract-facts` (default) | Marks separated pointer arguments `noalias` and emits `llvm.intr.assume` bounds and alignment facts. Required by most tiled contraction emitters |
| `contract-noalias` | Marks separated pointer arguments `noalias` (plus alignment assumptions) |
| `contract-bounds` | Adds `llvm.intr.assume` predicates for index arguments with proved exclusive upper bounds (plus alignment assumptions) |
| `none` | Ordinary emission without contract metadata |

Proofs show that each emitted fact holds for every valid caller.
`min_blocks_per_sm` (1 through 32) attaches an occupancy hint (`nvvm.minctasm`) to a native emission (updating the assurance label with `+occupancy-hint`).

## Instruction paths and labels

A site (`at=`) is either a symbolic `{kcert.id = "..."}` label (discoverable via `session.labels(stage)`) or a list of zero-based instruction positions in the decoded stage body:

```text
[3]       fourth instruction of the function body
[3, 1]    second instruction inside that loop
[4, 1, 2] third instruction inside the nested loop at [4, 1]
```

Passes can insert instructions, so numeric paths can shift after a rewrite.
For example, `loop.parallelize` inserts seven mapping instructions before its loop: in the increment tutorial, loop `[3]` becomes `[10]`.
On single-loop stages, omitting `at=` lets `Session.lower(...)` resolve the unique loop automatically.

## Rejection and internal errors

`Rejected` carries a stable `.code` string and a `.diagnostic` dictionary (see [`docs/API_STABILITY.md`](https://github.com/ut-infraai/kcert/blob/main/docs/API_STABILITY.md#28-error-codes)).
Common codes include `premise_missing`, `template_refused`, `policy_not_allowed`, `unverified_emission`, `replay_mismatch`, and `caller_rejected`.

`InternalError` means the compiler failed internally, for example by stack exhaustion.
It is never a refusal, so search loops that skip refused candidates stop on it.
`error.exception` holds the OCaml exception name.
If you see `Stack_overflow` on a large request, increase the stack and run the request again:

- native compiler: `ulimit -s <KiB>` in the shell that starts the compiler;
- bytecode compiler: `OCAMLRUNPARAM=l=<words>`, for example `l=64M`.

## Native build and launch

These operations use `Session.build()` and `kcert.launch` (and require LLVM/MLIR 22, `ptxas`, and a supported GPU to execute):

| Operation | Meaning |
| --- | --- |
| `session.build(out_dir, ...)` | Emits verified stage `.mlir` files and writes `manifest.json` (`BuildReceipt`) |
| `kcert.launch.load_build_manifest(path)` | Validates `kcert.build-receipt/v1`, launch shapes, ABI tokens, and artifacts |
| `kcert.launch.prepare_launch_plan(path, ...)` | Pure-CPU launch planning: lays out the 256B-aligned persistent scratch arena, subviews, scaled scalars, and TMA tensor maps |
| `kcert.launch.CompiledPipeline.from_build(path, ...)` | Compiles `.mlir` artifacts to PTX/cubin via the pinned NVVM backend, allocates the scratch arena on `.load()`, and validates/launches stages via `.prepare(...)` and `.launch(...)` |

[Bring your own kernel](../get-started/your-kernel.md) and [`docs/examples/quickstart.py`](https://github.com/ut-infraai/kcert/blob/main/docs/examples/quickstart.py) show complete native build and launch workflows.

## Command line (`kcert` / `python3 -m kcert.cli`)

The `kcert` CLI checks host readiness (`source_core`, LLVM/MLIR 22, `ptxas`, `cuobjdump`, libdevice, NVIDIA driver, and GPU target profile):

```sh
kcert doctor
# or without installing the console script:
PYTHONPATH=. python3 -m kcert.cli doctor --profile a100@v0
```

| Option | Meaning |
| --- | --- |
| `--json` | Emit a machine-readable JSON report |
| `--strict` | Require exact pinned toolchain content hashes (equivalent to `KCERT_STRICT_TOOLCHAIN=1`) |
| `--require-gpu` | Exit nonzero if no matching NVIDIA GPU is present |
| `--profile PROFILE` | Check against a specific target profile (`a100@v0` or `h100@v0`) |
| `--pins PINS` | Override the `toolchain_pins.json` path |

Use the Python `kcert.Session` API for admitting kernels, applying rewrites/passes, replaying recipes, and building binaries.

## Further reading

- [Pipeline Session API](pipeline-session.md): multi-stage `kcert.program/v1` pipelines, graph rewrites, and subgraph lowerings.
- [Pass catalogue](passes.md): every registered pass.
- [Supported features and limits](support.md): what source the compiler accepts.
- [Pass pipelines](../guides/pipelines.md): compose and transform multi-stage pipelines.
- [Compiler reference (maintainer manual)](https://github.com/ut-infraai/kcert/blob/main/docs/COMPILER_REFERENCE.md): full detail, including the accepted operation families.
- [`kcert/session.py`](https://github.com/ut-infraai/kcert/blob/main/kcert/session.py): the public `kcert.Session` client source.
