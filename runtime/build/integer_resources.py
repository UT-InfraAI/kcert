"""Map external binary inspection to the extracted model's resource request."""
import ctypes
import hashlib
import os
from runtime.launch.launch_wrapper import cuda, check_cuda, CudaDeviceManager


def cuda_device_identity(device):
    if cuda is None:
        raise RuntimeError("CUDA driver unavailable")
    uuid = ctypes.create_string_buffer(16)
    cuda.cuDeviceGetUuid_v2.argtypes = [ctypes.c_void_p, ctypes.c_int]
    cuda.cuDeviceGetUuid_v2.restype = ctypes.c_int
    check_cuda(cuda.cuDeviceGetUuid_v2(uuid, device), "device UUID")
    return "cuda-uuid:" + uuid.raw.hex()


ARCHITECTURE_PREFIX = "cuda-arch:"


def is_architecture_target(target):
    """Whether a target device names a target profile (`cuda-arch:<profile>`) rather than one GPU's UUID."""
    return isinstance(target, str) and target.startswith(ARCHITECTURE_PREFIX)


def native_identity(device, target=None):
    """The identity of a CUDA device with respect to a compiler target device.

    An architecture target `cuda-arch:<profile>` is satisfied by every device whose compute capability and
    name match that admitted profile; such a device answers with the target itself, so receipts built on
    one card verify on every card of the architecture. Otherwise the answer is the device's UUID identity.
    The pinned driver is checked separately by each launcher."""
    if is_architecture_target(target):
        from runtime import profiles
        profile = target[len(ARCHITECTURE_PREFIX):]
        cuda.cuDeviceComputeCapability.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.c_int]
        cuda.cuDeviceComputeCapability.restype = ctypes.c_int
        cuda.cuDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
        cuda.cuDeviceGetName.restype = ctypes.c_int
        major, minor = ctypes.c_int(), ctypes.c_int()
        check_cuda(cuda.cuDeviceComputeCapability(ctypes.byref(major), ctypes.byref(minor), device), "device capability")
        name = ctypes.create_string_buffer(256)
        check_cuda(cuda.cuDeviceGetName(name, len(name), device), "device name")
        try:
            if profiles.device_matches(profile, (major.value, minor.value), name.value.decode()):
                return target
        except (KeyError, ValueError):
            pass
    return cuda_device_identity(device)


_native_limits = {}


def inspect_native_limits(binary, entry_point, target=None):
    """Load `binary` on device 0 and read the entry point's block-thread limit and the device identity.

    A build inspects each binary several times (build, replay check, verification), and each inspection
    creates a CUDA context (about 0.2 s). Answers are reused within the process for the same binary bytes,
    entry point, target and visible devices."""
    if cuda is None:
        raise RuntimeError("CUDA driver unavailable")
    key = (hashlib.sha256(bytes(binary)).hexdigest(), entry_point, target, os.environ.get("CUDA_VISIBLE_DEVICES"))
    if key not in _native_limits:
        _native_limits[key] = _inspect_native_limits(binary, entry_point, target)
    return dict(_native_limits[key])


def _inspect_native_limits(binary, entry_point, target):
    manager = CudaDeviceManager()
    module = ctypes.c_void_p()
    cuda.cuModuleUnload.argtypes = [ctypes.c_void_p]
    cuda.cuModuleUnload.restype = ctypes.c_int
    cuda.cuFuncGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_void_p]
    cuda.cuFuncGetAttribute.restype = ctypes.c_int
    try:
        check_cuda(cuda.cuModuleLoadData(ctypes.byref(module), binary), "load inspected binary")
        function = ctypes.c_void_p()
        check_cuda(cuda.cuModuleGetFunction(ctypes.byref(function), module, entry_point.encode()), "inspect entry point")
        maximum = ctypes.c_int()
        check_cuda(cuda.cuFuncGetAttribute(ctypes.byref(maximum), 0, function), "maximum block threads")
        return {"device": native_identity(manager.device, target), "maximum_block_threads": maximum.value}
    finally:
        if module.value:
            cuda.cuModuleUnload(module)
        if manager.ctx:
            cuda.cuCtxDestroy_v2(manager.ctx)
            manager.ctx = None


def model_resource_request(client, binding, resources, binary_digest, native_limits):
    threads = binding["block_dim"][0] * binding["block_dim"][1] * binding["block_dim"][2]
    warps = (threads + 31) // 32
    registers = resources["reg_count"]
    registers_per_warp = ((registers + 3) // 4) * 4 * 32
    registers_per_warp = ((registers_per_warp + 255) // 256) * 256
    return {
        "target": client.target_identity(native_limits["device"]),
        "entry_point": binding["entry_point"], "binary_digest": binary_digest,
        "registers_per_thread": registers, "allocated_registers_per_block": warps * registers_per_warp,
        "static_workgroup_bytes": resources["static_smem_bytes"],
        "local_bytes_per_thread": resources["local_bytes"], "stack_bytes_per_thread": resources["stack_bytes"],
        "maximum_block_threads": native_limits["maximum_block_threads"],
    }
