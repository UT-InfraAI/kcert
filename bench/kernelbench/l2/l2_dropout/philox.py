"""Pinned PyTorch default-generator reservation for dense FP32 dropout.

The launch geometry follows the pinned `dropout_cuda` host code
(aten/src/ATen/native/cuda/Dropout.cu at TORCH_REVISION, lines 392-398):

    block_size = 256
    blocks_per_sm = maxThreadsPerMultiProcessor / block_size
    grid.x = min(multiProcessorCount * blocks_per_sm, ceil(nelem / block_size))
    counter_offset = ((nelem - 1) / (block_size * grid.x * UNROLL) + 1) * UNROLL

with UNROLL = 4 (line 35). The vec4 kernel (lines 55-57, 68-70) gives thread
`idx = blockIdx.x * blockDim.x + threadIdx.x` Philox subsequence `idx` and
strides by `gridDim.x * blockDim.x * VEC` words, so the stream depends on the
device only through the two device properties above.
"""
import ctypes
from dataclasses import dataclass
from pathlib import Path

TORCH_REVISION = '70d99e998b4955e0049d13a98d77ae1b14db1f45'
BLOCK, VECTOR, UNROLL = 256, 4, 4
# CU_DEVICE_ATTRIBUTE_MAX_THREADS_PER_MULTIPROCESSOR, the driver attribute
# behind cudaDeviceProp::maxThreadsPerMultiProcessor.
MAX_THREADS_PER_SM_ATTRIBUTE = 39


@dataclass(frozen=True)
class LaunchLimits:
    """The two device properties the pinned dropout launch reads."""
    sms: int
    sm_threads: int

    def __post_init__(self):
        if self.sms <= 0 or self.sm_threads < BLOCK:
            raise ValueError('dropout launch needs at least one SM with room for one 256-thread block')


A100 = LaunchLimits(108, 2048)


def geometry(words, limits=A100):
    """Return (Philox subsequences, counter reservation) of the pinned dropout launch."""
    if words <= 0 or words % VECTOR:
        raise ValueError('Philox geometry requires a positive multiple of four FP32 words')
    blocks_per_sm = limits.sm_threads // BLOCK
    grid = min(limits.sms * blocks_per_sm, (words + BLOCK - 1) // BLOCK)
    return BLOCK * grid, ((words - 1) // (BLOCK * grid * UNROLL) + 1) * UNROLL


def device_limits(torch, device):
    """Read the launch limits of `device` as the pinned dropout launch reads them."""
    if torch.version.git_version != TORCH_REVISION:
        raise ValueError('this adapter requires the audited PyTorch revision')
    if device.type != 'cuda' or torch.cuda.current_device() != device.index:
        raise ValueError('Philox reservation must use the current CUDA device')
    torch.cuda.init()
    properties = torch.cuda.get_device_properties(device)
    driver = ctypes.CDLL('libcuda.so.1')
    max_threads = ctypes.c_int()
    if driver.cuDeviceGetAttribute(ctypes.byref(max_threads), MAX_THREADS_PER_SM_ATTRIBUTE, device.index) != 0:
        raise RuntimeError('failed to query maximum resident threads per CUDA SM')
    return LaunchLimits(properties.multi_processor_count, max_threads.value)


def build(directory):
    from torch.utils.cpp_extension import load

    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    return load('kdv_l2_dropout_philox', [str(Path(__file__).with_suffix('.cpp'))],
                with_cuda=True, extra_cflags=['-O2'], build_directory=str(directory))


class Reservation:
    def __init__(self, torch, adapter, device, elements, *, state=None):
        self.limits = device_limits(torch, device)
        self.torch, self.adapter, self.device = torch, adapter, device
        self.threads, self.increment = geometry(elements, self.limits)
        self.state = state
        if state is not None and (
                state.device != device or state.dtype != torch.int64 or state.shape != (2,) or
                not state.is_contiguous() or state.data_ptr() % 8):
            raise ValueError('Philox state needs two aligned contiguous int64 CUDA words')

    def __call__(self):
        with self.torch.cuda.device(self.device):
            if self.state is None:
                self.adapter.reserve_philox(self.increment, 0, 0)
            else:
                stream = self.torch.cuda.current_stream(self.device).cuda_stream
                self.adapter.reserve_philox(self.increment, self.state.data_ptr(), stream)
