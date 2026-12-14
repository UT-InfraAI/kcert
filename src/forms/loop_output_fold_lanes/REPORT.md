The registered two-dimensional lane mapper is exact, but it makes no material
standalone performance improvement. It is a staging prerequisite for #252;
private output-carry fusion and bounded shared K windows remain required.

The reviewed-main union at `9c1637fd` includes main `b1fd7d8e` and has own-tree
implementation identity `350acf6466fddde0a038c68c26b1da6a180be63f82cea1604c6064b738640fae`
and native executable SHA256
`25eed33ff57116f0fc57d8f8f8780501474db0242fc0d13dd95de93b8f77932c`.
Fresh records pass 216 public callers, 16 bounded native callers, 16 native
cases per memcheck/synccheck, fresh full-shape owned replay/refusal, and both
original-shape seeds with bounded output/input/guard checks. The combined
strict audit closes 12,675 entries plus 10 supplemental division/codec/target
closures; all 514 numerical dependency sets match. Fresh integrated medians:

| Seed | Prior registered columns, ms | Registered lanes, ms | Eager, ms | torch.compile, ms |
| --- | ---: | ---: | ---: | ---: |
| 731 | 179.306503 | 179.302399 | 16.245760 | 16.289791 |
| 19 | 177.726471 | 178.910202 | 16.243711 | 16.504831 |

The new mapping has no material performance benefit on its own, and its
seed-19 loss is retained. [Integrated evidence](evidence/integrated-350a/manifest.json)
is bound to this source and executable. [Earlier evidence](evidence/pre-union-591d/manifest.json)
remains tied to its original identity as recorded below.

The preserved source at `d7ee710e` has implementation identity
`591d02d9ab6bab896faecf7de4a190576b192eb19fa4dc5294bc06ba17451b83` and own-tree
native executable SHA256
`e1e9ceaa312fea5d4c1036905518f0f40acffc2ac014021a2b62e86cc7ce89c6`.
These records precede the independent #282 integration union. They will not be
relabeled for a later compiler identity.

The [pinned upstream package](../../bench/problems/kernelbench_irregular_matmul/upstream/provenance.json)
contains revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`, source, evaluator
and license hashes. The declared ordinary ordered-FMA MLIR remains SHA256
`f5f18a859e9b1c42480c4fde5432f1d971aa604ec9f50688af631d2a654a1ae9` with original
M=8205, N=5921, K=2949, FP32 data, increasing K, the unchanged caller schema and
full initialized inputs. The pinned evaluator uses atol=rtol=1e-4 and
`equal_nan=False`. Both full trials below are bit-exact against the independent
ordered-FMA oracle, and the actual pinned PyTorch eager/compiled Model also
matches that oracle on these inputs.

| Seed | Prior registered columns, ms | Registered lanes, ms | Eager, ms | torch.compile, ms |
| --- | ---: | ---: | ---: | ---: |
| 731 | 178.902023 | 178.713593 | 16.066561 | 16.414721 |
| 19 | 181.163010 | 178.788345 | 16.340992 | 16.176128 |

Each median has seven complete resident operator CUDA-event samples. Separate
synchronized host samples are retained. TF32 is disabled and Torch matmul
precision is `highest`. Inputs are actual full CPU `torch.rand` shapes from
one seeded generator, A then B, preserving the upstream protocol. Native
validation streams every input and output byte in bounded chunks and checks
all guards, covering all 48,581,805 outputs for every candidate. Only data and
independent source-oracle files are read from the earlier study tree; no proof,
compiler executable, replay or native receipt is borrowed.

Both candidates start with registered exact K tiling `[32,1]` and inner unroll
hint 32. The prior output mapper uses columns `[216,128,4]` with static launch.
The new mapper uses `[65,47,16,16]`. It gives each thread up to eight source row
and eight source column iterations. It retains those loops and their ordered
K reductions; it has no shared staging or private reduction product yet.
The old/new register counts are 30/39, with zero stack, local or shared bytes.

The combined proof/extraction build passes. The strict audit closes 12,672
entries, the supplemental division/codec/target audit closes 10, and all 514
numerical constants retain their exact reviewed dependency sets. Public tests
cover 216 complete callers across three geometries, FMA and separate mul/add,
rounding, negative zero, aliases, partial/empty work, fresh replay, parser and
refusal cases. Sixteen native callers composed with the exact owned bridge and
FP32 cache check every allocation byte; both memcheck and synccheck report zero
errors. Thirty integrity tests and static admitted/layer/extraction/protected
checks pass.

Reproduce with this checkout's own compiler and the authorized GPU1 host:

```sh
. <toolchain>/hosts/a100-host/activate
make -j4 proof
python3 extract/build_public.py --backend native --destination outputs/lanes/compiler
python3 test/lane_output_source.py --executable outputs/lanes/compiler/public-native/source_core --output outputs/lanes/source
CUDA_VISIBLE_DEVICES=1 python3 test/lane_output_native.py --executable outputs/lanes/compiler/public-native/source_core --output outputs/lanes/native
CUDA_VISIBLE_DEVICES=1 python3 test/lane_output_full.py --executable outputs/lanes/compiler/public-native/source_core --output outputs/lanes/full --package bench/problems/kernelbench_irregular_matmul --data DATA_DIRECTORY --repetitions 7
```

`DATA_DIRECTORY` supplies the hash-checked `inputs.json`, `oracle.json`, input
files and `ordered-fma-output.bin`, regenerated with the workload package's
pinned full-shape generator and independent C++ FMA oracle. All CUDA phases,
including native module inspection, allocations, validation and timings, use
a GPU timing lock file; slow source replay stays outside the lock.
