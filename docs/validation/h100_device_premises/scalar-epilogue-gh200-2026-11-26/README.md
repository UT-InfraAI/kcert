# Hopper scalar epilogue instructions

The PTX ISA specifies a relative error bound of 2⁻¹¹ for `tanh.approx.f32`, signed zero and subnormal passthrough, infinities mapped to ±1, and a NaN result for NaN inputs. [PTX ISA 8.8, §9.7.3.22](https://docs.nvidia.com/cuda/archive/12.9.0/parallel-thread-execution/index.html#floating-point-instructions-tanh)

The survey on a GH200 covered every subnormal word, both signed zeros, both infinities, twelve quiet and signaling NaNs, and 4,161,536 normal words spanning both signs and every finite binade. The largest measured normal-input relative error was 9.9124 × 10⁻⁶. All sampled inputs with `|x| >= 16` yielded signed one. That finite saturation observation is outside the stated premise.

The existing positive-normal reciprocal-square-root survey was rerun for the scalar epilogue. The GH200 returned a result within the documented allowance for all 2,130,706,432 inputs. The proposed scalar operation uses the same positive-normal envelope as the existing GroupNorm premise. A normalization chain must establish this domain at its operand.

Run the surveys on an allocated Hopper GPU. The report includes the compiler version, source, executable and SASS hashes, and the inputs with the largest observed errors. [Device report](report.json)

```sh
nvcc -O3 -arch=sm_90a -ftz=false test/native/h100_tanh_fp32.cu -o h100_tanh_fp32
cuobjdump --dump-sass h100_tanh_fp32 | grep MUFU.TANH
./h100_tanh_fp32

nvcc -O3 -arch=sm_90a -ftz=false test/native/h100_rsqrt_fp32_positive_normal.cu -o h100_rsqrt_fp32_positive_normal
cuobjdump --dump-sass h100_rsqrt_fp32_positive_normal | grep MUFU.RSQ
./h100_rsqrt_fp32_positive_normal
```

The native survey supplies evidence for the hardware premise. The Rocq theorems take model accuracy and device agreement as hypotheses. The `h100@v0` specification additions require explicit maintainer review before merge.
