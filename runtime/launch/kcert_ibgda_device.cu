// Minimal-TCB IBGDA device wrapper and host lifecycle shim for KCert.
//
// Compiles cleanly against NVSHMEM 2.11+ (e.g. TACC Vista GH200, CUDA 12.5+):
//   1. Relocatable device object for nvlink with MLIR-emitted PTX:
//        nvcc -O3 -arch=sm_90a -dc -I${TACC_NVSHMEM_INC} \
//          kcert_ibgda_device.cu -o kcert_ibgda_device_sm_90a.o
//   2. Host shared library for Python ctypes lifecycle calls (zero PyTorch ABI):
//        nvcc -O3 -arch=sm_90a -DKCERT_IBGDA_HOST_ONLY -shared -Xcompiler -fPIC \
//          -I${TACC_NVSHMEM_INC} kcert_ibgda_device.cu \
//          -o libkcert_ibgda_host_sm_90a.so -L${TACC_NVSHMEM_LIB} -lnvshmem_host -lcuda
//   3. Combined RDC build:
//        nvcc -O3 -arch=sm_90a -rdc=true -I${TACC_NVSHMEM_INC} \
//          kcert_ibgda_device.cu -L${TACC_NVSHMEM_LIB} -lnvshmem_host -lnvshmem_device -lcuda

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <cuda.h>
#include <cuda_runtime.h>
#include <nvshmem.h>
#include <nvshmemx.h>

// ---------------------------------------------------------------------------
// 1. Device-side wrappers (extern "C" __device__ __noinline__ for nvlink)
// ---------------------------------------------------------------------------
#ifndef KCERT_IBGDA_HOST_ONLY

extern "C" __device__ __noinline__ void kcert_ibgda_putmem_nbi_block(
    void* dst,
    const void* src,
    size_t nbytes,
    int pe) {
  nvshmemx_putmem_nbi_block(dst, src, nbytes, pe);
}

extern "C" __device__ __noinline__ void kcert_ibgda_quiet(void) {
  nvshmem_quiet();
}

extern "C" __device__ __noinline__ void kcert_ibgda_signal_op(
    uint64_t* sig_addr,
    uint64_t signal,
    int sig_op,
    int pe) {
  const int mapped_op = (sig_op == 1) ? NVSHMEM_SIGNAL_ADD : NVSHMEM_SIGNAL_SET;
  nvshmemx_signal_op(sig_addr, signal, mapped_op, pe);
}

#endif  // KCERT_IBGDA_HOST_ONLY

// ---------------------------------------------------------------------------
// 2. Host-side C lifecycle shim (extern "C" for Python ctypes, zero PyTorch ABI)
// ---------------------------------------------------------------------------

extern "C" int kcert_ibgda_uniqueid_size(void) {
  return static_cast<int>(sizeof(nvshmemx_uniqueid_t));
}

extern "C" int kcert_ibgda_get_uniqueid(void* out_uid) {
  if (out_uid == nullptr) {
    return -1;
  }
#ifdef NVSHMEMX_UNIQUEID_INITIALIZER
  nvshmemx_uniqueid_t uid = NVSHMEMX_UNIQUEID_INITIALIZER;
#else
  nvshmemx_uniqueid_t uid;
  std::memset(&uid, 0, sizeof(uid));
#endif
  const int rc = nvshmemx_get_uniqueid(&uid);
  if (rc != 0) {
    return rc;
  }
  std::memcpy(out_uid, &uid, sizeof(uid));
  return 0;
}

extern "C" int kcert_ibgda_init_uniqueid(const void* uid, int rank, int world_size) {
  if (uid == nullptr || rank < 0 || world_size <= 0 || rank >= world_size) {
    return -1;
  }
#ifdef NVSHMEMX_UNIQUEID_INITIALIZER
  nvshmemx_uniqueid_t local_uid = NVSHMEMX_UNIQUEID_INITIALIZER;
#else
  nvshmemx_uniqueid_t local_uid;
  std::memset(&local_uid, 0, sizeof(local_uid));
#endif
  std::memcpy(&local_uid, uid, sizeof(local_uid));

#ifdef NVSHMEMX_INIT_ATTR_INITIALIZER
  nvshmemx_init_attr_t attr = NVSHMEMX_INIT_ATTR_INITIALIZER;
#else
  nvshmemx_init_attr_t attr;
  std::memset(&attr, 0, sizeof(attr));
#endif
  nvshmemx_set_attr_uniqueid_args(rank, world_size, &local_uid, &attr);
  return nvshmemx_hostlib_init_attr(NVSHMEMX_INIT_WITH_UNIQUEID, &attr);
}

extern "C" void* kcert_ibgda_malloc(size_t nbytes) {
  return nvshmem_malloc(nbytes);
}

extern "C" void kcert_ibgda_free(void* ptr) {
  if (ptr != nullptr) {
    nvshmem_free(ptr);
  }
}

extern "C" int kcert_ibgda_module_init(CUmodule mod) {
  if (mod == nullptr) {
    return -1;
  }
  return nvshmemx_cumodule_init(mod);
}

extern "C" int kcert_ibgda_module_finalize(CUmodule mod) {
  if (mod == nullptr) {
    return -1;
  }
  return nvshmemx_cumodule_finalize(mod);
}

extern "C" void kcert_ibgda_barrier_all_on_stream(CUstream stream) {
  nvshmemx_barrier_all_on_stream(reinterpret_cast<cudaStream_t>(stream));
}

extern "C" void kcert_ibgda_barrier_all(void) {
  nvshmem_barrier_all();
}

extern "C" int kcert_ibgda_my_pe(void) {
  return nvshmem_my_pe();
}

extern "C" int kcert_ibgda_n_pes(void) {
  return nvshmem_n_pes();
}

extern "C" void kcert_ibgda_finalize(void) {
  nvshmemx_hostlib_finalize();
}
