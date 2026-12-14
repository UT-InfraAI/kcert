# Packed TFloat32 loads at K = 32768

The proposed deep premise applies to the non-FTZ TFloat32 descriptor with
dimensions `[32, 1024, rows]`, byte strides `[128, 131072]`, a
`[32, 1, 128]` box, unit element strides and SW128. The original premise
covers the earlier descriptors. The deep premise assumes a complete
in-bounds input box.

On the Vista GH200 in job 1172588, CUDA 12.3.107 decoded 147,456 words
exactly across 18 unicast and multicast cases. The inputs exercise both
sides of TF32 ties and signed zero. The chunk indices include 511, 512 and
1023. Additional partial and fully out-of-bounds row and chunk controls
returned zero where expected. Those controls are outside the proposed
in-bounds premise. All destination guard bytes were preserved.

From this directory on the pinned Hopper host, build and run the test.

```bash
nvcc -std=c++17 -arch=sm_90a -O2 litmus.cu -lcuda -o deep_rne_litmus
./deep_rne_litmus
```
