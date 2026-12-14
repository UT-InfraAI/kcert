# TMA im2col litmus

Device tests for `h100_tma_im2col_conformance` ([TmaIm2col.v](../../../src/spec/target/TmaIm2col.v)) and `h100_tma_im2col5_conformance` ([TmaIm2col5.v](../../../src/spec/target/TmaIm2col5.v)). A run with no violation is evidence, not proof.

## November 2026 runs (GH200)
The older probes (`test/native/check_h100_tma_im2col.py` and `check_h100_tma_im2col5.py`) had already run on TACC Vista, but the results were never recorded here. The premise statements are unchanged since then, apart from the namespace rename.

| Record | Cases | Words checked | Failures |
| --- | --- | --- | --- |
| [rank 4, 2026-11-19](2026-11/rank4-2026-11-19.json) | 7 | 17,809,408 | 0 |
| [rank 4, 2026-11-24](2026-11/rank4-2026-11-24.json) | 7 | 17,809,408 | 0 |
| [rank 5, 2026-11-19](2026-11/rank5-2026-11-19.json) | 6 | 61,341,696 | 0 |

They cover boxes of 128 and 256 pixels and destinations 0 to 3 KB past the base. They show that the expected bytes arrive, but not that no extra bytes do.

## Wider litmus
Run on 2026-12-08 on a GH200 120GB (driver 615.71.09), full record in [gh200.json](gh200.json):

| Group | Maps (rank 4 / rank 5) | Loads | Words checked | Wrong words | Incomplete loads | Completed with 16 bytes too many expected |
| --- | --- | --- | --- | --- | --- | --- |
| Production geometries | 11 / 5 | 8,192 | 57,671,680 | 0 | 0 | 0 of 8,192 |
| Random over the premise domain | 761 / 739 | 96,000 | 474,472,448 | 0 | 0 | 0 of 12,032 |
| Strided (`h100_tma_im2col_strided_conformance`) | 13 / 0 | 6,656 | 13,631,488 | 0 | 0 | 0 of 6,656 |

No load left bytes over or wrote outside its box. Each of the five wrong models differs from the device on thousands of loads in every group, so the check can detect a misplaced word.

**The control that expects 16 bytes too few traps.** CUDA returns error 719 and the test writes no data ([record](gh200-minus16.json)), so too small an expected count is detected. In the first run this control hit its 300 s watchdog, probably because its threads polled up to 100,000,000 times. [litmus.cu](litmus.cu) now polls 1,000,000 times in this mode.

Compared with the November probes, [litmus.cu](litmus.cu) and [run.py](run.py) add:
- exact completion: no bytes left over, and a control that expects 16 bytes more and must not complete;
- 16 production geometries, including the 64-pixel split-K boxes and the zero-corner folded and compact-volume maps;
- 1,500 random maps over the whole premise domain (corners, offsets, 1 to 256 pixels, any base pixel), with destination pages up to the shared memory limit;
- a check that nothing outside the box is written.

`python run.py --self-check` compares the expected image with the older probes' independent model and checks that every generated case is in the premise domain.

## Strided maps
`contraction.strided_leaf` `conv_nhwc_splitk` encodes im2col maps with element strides above 1 when the convolution has a stride (`wcs_partials_maps`, `subgraphs.ml`). The H100 recipes of L3 models 09 and 10 use stride 2. The two premises above cover element strides of 1 only. `h100_tma_im2col_strided_conformance` ([TmaIm2colStrided.v](../../../src/spec/target/TmaIm2colStrided.v)) covers the class of the 13 strided geometries: rank 4, 64 pixels per column, the same stride (2, 3, 4, 7 or 8) in W and H, and at most 9 filter taps per dimension. No theorem uses it yet. Rank 5 was not tested with strides.

```bash
nvcc -cubin -arch=sm_90a -std=c++17 litmus.cu -o litmus.cubin
python run.py litmus.cubin GPU_LOCK_FILE out.json    # "-" for no lock; needs torch
```
