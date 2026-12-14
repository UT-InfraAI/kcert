// Register sub-partition litmus (#1115). Build: nvcc -O3 -arch=sm_80 -maxrregcount=R -o kR regbank.cu; run: CUDA_VISIBLE_DEVICES=1 flock /tmp/kdv-a100-gpu1-timing.lock ./kR THREADS
#include <cstdio>
#include <cuda_runtime.h>
#define K 240
__device__ int live[256]; __device__ int peak[256];
extern "C" __global__ void sink(const float* __restrict__ in, float* out, long long spin) {
  float v[K];
#pragma unroll
  for (int i = 0; i < K; ++i) v[i] = in[threadIdx.x * K + i];
  unsigned sm; asm volatile("mov.u32 %0, %%smid;" : "=r"(sm));
  if (threadIdx.x == 0) { int c = atomicAdd(&live[sm], 1) + 1; atomicMax(&peak[sm], c); }
  long long t0 = clock64(); while (clock64() - t0 < spin) {}
  __syncthreads();
  if (threadIdx.x == 0) atomicSub(&live[sm], 1);
  float s = 0.f;
#pragma unroll
  for (int i = 0; i < K; ++i) s = s * v[i] + v[K - 1 - i];
  out[blockIdx.x * blockDim.x + threadIdx.x] = s;
}
int main(int argc, char** argv) {
  int threads = atoi(argv[1]);
  cudaFuncAttributes a; cudaFuncGetAttributes(&a, sink);
  int occ = -1; cudaError_t oe = cudaOccupancyMaxActiveBlocksPerMultiprocessor(&occ, sink, threads, 0);
  int sms; cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, 0);
  float *in, *out; cudaMalloc(&in, 1024 * K * 4); cudaMemset(in, 0, 1024 * K * 4);
  int blocks = sms * 4; cudaMalloc(&out, (size_t)blocks * threads * 4);
  sink<<<blocks, threads>>>(in, out, 20000000LL);
  cudaError_t le = cudaGetLastError(); cudaError_t se = cudaDeviceSynchronize();
  int pk[256] = {0}; int mx = 0, mn = 1 << 30;
  if (le == cudaSuccess && se == cudaSuccess) { cudaMemcpyFromSymbol(pk, peak, sizeof pk);
    for (int i = 0; i < sms; ++i) { if (pk[i] > mx) mx = pk[i]; if (pk[i] < mn) mn = pk[i]; } }
  printf("threads=%d numRegs=%d localBytes=%zu occupancyAPI=%d(%s) launch=%s sync=%s observed_peak_blocks_per_sm=[%d,%d]\n",
    threads, a.numRegs, a.localSizeBytes, occ, cudaGetErrorString(oe), cudaGetErrorString(le), cudaGetErrorString(se), mn, mx);
  return 0;
}
