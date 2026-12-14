# Aligned legacy convolution bulk stores on GH200

CUDA 12.3.107 on Vista job 1172901, node gh200-node, ran the existing
bulk-store probe with a global-memory tensor map, a WGMMA consumer, and
the full producer, eight-stage ring and dynamic shared-memory features.
Each case covered one and two CTAs per SM, both with and without a
concurrent kernel. The FP32 output view is packed rank 3 and its
unswizzled store box is `(64, 128, 1)`.

| Row pitch in words | Tensor extents | Protocol records | Published words checked | Failures |
| ---: | --- | ---: | ---: | ---: |
| 1024 | `(16384, 128, 2)` | 4 | 33,554,432 | 0 |
| 1020 | `(16320, 128, 2)` | 4 | 31,457,280 | 0 |

The pitch-1020 run also checks the last 60 words of each row. Those words
lie beyond its final complete 64-word store and retain the sentinel.
Both reports preserve launch parameters, source and binary hashes and
per-run mismatch and guard counts.

The older KernelBench L1-063 v7 convolution issued `UTMASTG.3D` at
plane position `oh*1022 + ow0`. With `ow0` a multiple of 64, the start
on every odd row is 2 modulo 4 words. The H100 PCIe
pitch-1022 bisections all stopped with an illegal instruction, whereas the
aligned exact-shape control with every feature passed. Adding the 16-byte check
and emitting guarded direct stores for unaligned halves passed both L1-063 seeds,
taking 0.56–0.64 ms more convolution time than direct stores.

The GH200 records exercise the rank-3 store protocol. Current
public convolution uses the direct-store default. The checker
`wc_store_tmab` requires a full half and a 16-byte inner start.
`wc_store_aligned_epoch_matches_unit` proves that, under this check,
the packed output epoch publishes precisely the unit's source-related
words, including for callers with partially active batch rows. A scoped
selector still needs to bind its four-stage descriptor and
shared-storage layout, aligned-half publication and output map to the
same checked launch. [Aligned output model](../../../../src/analyses/numerics/WgmmaConvStore.v)

The im2col store path uses separate `(8, 64, 1)` and `(8, 32, 1)` per-warp
output maps, and the multicast path has its own cross-CTA release accounting.

Run the controls from the repository root with the pinned CUDA compiler
and a GH200 allocation.

```sh
probe="$SCRATCH/h100-legacy-store"
python3 -B test/native/check_h100_tma_bulk_store.py --build-only \
  --nvcc "$CUDA_HOME/bin/nvcc" --output "$probe/build"
for pitch in 1024 1020; do
  python3 -B test/native/check_h100_tma_bulk_store.py \
    --prebuilt "$probe/build" --output "$probe/aligned-$pitch" \
    --features wgmma,producer,bigsmem,ring8 --map-global \
    --row-pitch "$pitch" --case "aligned-$pitch,$((16 * pitch)),128,2,128" --rounds 2
done
```
