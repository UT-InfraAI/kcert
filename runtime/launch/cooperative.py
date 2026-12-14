"""Cooperative launches of grid-barrier kernels (P2 of study/compiler_requests/rnn-persistent/REQUEST.md).

A kernel whose build binding has ``"cooperative": true`` contains grid barriers: the sense-reversal sequence of
the premise ``a100_grid_barrier_conformance`` (spec/target/GridBarrier.v) on a launch-private counter. Its
correctness theorems hold for every launch that finishes. Whether the launch finishes needs every block resident
at once (co-residency, P2), which no theorem states; this module is the runtime contract for it. None of it is
trusted for correctness: a wrong refusal costs performance, and a launch that is not co-resident can only hang.

- ``check_cooperative_grid`` (plan time): resident blocks per SM of the inspected build (runtime/build/occupancy.py)
  times the multiprocessors must cover the grid, which must be one-dimensional with 1 <= n < 2^31.
- ``minimum_blocks_per_sm`` (build time): the ``min_blocks_per_sm`` hint (emit/OccupancyHint.v, ``.minnctapersm``)
  that lets ptxas allocate registers so that the grid fits.
- ``GridBarrierCounter``: the counter, a 32-bit word in its own 128-byte-aligned allocation (cuMemAlloc returns
  256-byte-aligned memory), zeroed before each launch on the launch's stream, as the premise assumes.
- ``launch_cooperative``: the driver's occupancy query, then ``cuLaunchCooperativeKernel``; the driver's refusal
  (CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE) raises ``CooperativePlanRejected``, a plan failure.
- ``LaunchWatchdog``: a hang must not hold the GPU lock forever. A cooperative launch that has not finished within
  the timeout cannot be cancelled in its context, so the watchdog writes a record and ends the process; the
  lock (a flock) is released with it.
"""
from __future__ import annotations

import ctypes
import json
import os
import sys
import threading
import time
from pathlib import Path
from typing import Any

from runtime.build import occupancy

CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE = 720
CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT = 16
CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH = 95
GRID_BLOCK_LIMIT = 2 ** 31  # the premise's 1 <= n < 2^31
COUNTER_BYTES = 128
COUNTER_ALIGNMENT = 128
WATCHDOG_EXIT_CODE = 86
DEFAULT_WATCHDOG_SECONDS = float(os.environ.get("KCERT_COOPERATIVE_WATCHDOG_SECONDS", "120"))


class CooperativePlanRejected(ValueError):
    """The grid cannot be co-resident on this build and device: the plan fails, it is never launched."""


def grid_blocks(binding: dict[str, Any]) -> int:
    grid = list(binding["grid_dim"])
    if len(grid) != 3 or grid[1] != 1 or grid[2] != 1:
        raise CooperativePlanRejected("cooperative: the grid must be one-dimensional")
    if "block_dim" in binding:
        block = list(binding["block_dim"])
        if len(block) != 3 or block[1] != 1 or block[2] != 1 or int(block[0]) < 1:
            raise CooperativePlanRejected("cooperative: the thread block must be one-dimensional")
    n = int(grid[0])
    if not 1 <= n < GRID_BLOCK_LIMIT:
        raise CooperativePlanRejected("cooperative: the grid must have 1 <= n < 2^31 blocks")
    return n


def minimum_blocks_per_sm(blocks: int, multiprocessors: int) -> int:
    """The ``min_blocks_per_sm`` request that makes ``blocks`` co-resident on ``multiprocessors`` SMs."""
    if multiprocessors <= 0:
        raise ValueError("cooperative: the multiprocessor count must be positive")
    return -(-blocks // multiprocessors)


def check_cooperative_grid(profile: str, receipt: dict[str, Any], binding: dict[str, Any],
                           multiprocessors: int) -> dict[str, Any]:
    """Plan-time co-residency check on an inspected build; raises CooperativePlanRejected."""
    if not binding.get("cooperative"):
        raise ValueError("cooperative: the binding is not cooperative")
    blocks = grid_blocks(binding)
    resources = receipt["resources"]
    threads = binding["block_dim"][0] * binding["block_dim"][1] * binding["block_dim"][2]
    resident = occupancy.resident_blocks(profile, threads, resources["reg_count"], resources["static_smem_bytes"],
                                         binding.get("dynamic_smem_bytes", 0))
    capacity = resident["blocks_per_sm"] * multiprocessors
    record = {**resident, "multiprocessors": multiprocessors, "grid": blocks, "co_resident_capacity": capacity,
              "min_blocks_per_sm": minimum_blocks_per_sm(blocks, multiprocessors)}
    if blocks > capacity:
        raise CooperativePlanRejected(f"cooperative: grid {blocks} exceeds {resident['blocks_per_sm']} resident "
                                      f"blocks per SM x {multiprocessors} SMs = {capacity}")
    return record


def _bind(cuda) -> None:
    if getattr(cuda, "_kdsl_cooperative_bound", False):
        return
    cuda.cuLaunchCooperativeKernel.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
                                               ctypes.c_uint, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
                                               ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)]
    cuda.cuLaunchCooperativeKernel.restype = ctypes.c_int
    cuda.cuOccupancyMaxActiveBlocksPerMultiprocessor.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_void_p,
                                                                 ctypes.c_int, ctypes.c_size_t]
    cuda.cuOccupancyMaxActiveBlocksPerMultiprocessor.restype = ctypes.c_int
    cuda.cuMemsetD32Async.argtypes = [ctypes.c_uint64, ctypes.c_uint, ctypes.c_size_t, ctypes.c_void_p]
    cuda.cuMemsetD32Async.restype = ctypes.c_int
    cuda.cuMemAlloc_v2.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_size_t]
    cuda.cuMemAlloc_v2.restype = ctypes.c_int
    cuda.cuMemFree_v2.argtypes = [ctypes.c_uint64]
    cuda.cuMemFree_v2.restype = ctypes.c_int
    cuda.cuCtxGetDevice.argtypes = [ctypes.POINTER(ctypes.c_int)]
    cuda.cuCtxGetDevice.restype = ctypes.c_int
    cuda.cuDeviceGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_int]
    cuda.cuDeviceGetAttribute.restype = ctypes.c_int
    cuda.cuStreamQuery.argtypes = [ctypes.c_void_p]
    cuda.cuStreamQuery.restype = ctypes.c_int
    cuda._kdsl_cooperative_bound = True


def _check(result: int, what: str) -> None:
    if result != 0:
        raise RuntimeError(f"{what}: code {result}")


class GridBarrierCounter:
    """The launch-private counter: its own allocation, 128-byte aligned, zeroed before each launch."""

    def __init__(self, cuda):
        _bind(cuda)
        self.cuda = cuda
        self.pointer = ctypes.c_uint64()
        _check(cuda.cuMemAlloc_v2(ctypes.byref(self.pointer), COUNTER_BYTES), "allocate grid-barrier counter")
        if self.pointer.value % COUNTER_ALIGNMENT:
            self.free()
            raise RuntimeError("grid-barrier counter is not 128-byte aligned")

    def zero(self, stream=None) -> None:
        _check(self.cuda.cuMemsetD32Async(self.pointer.value, 0, COUNTER_BYTES // 4, stream), "zero counter")

    def free(self) -> None:
        if self.pointer.value:
            _check(self.cuda.cuMemFree_v2(self.pointer.value), "free grid-barrier counter")
            self.pointer = ctypes.c_uint64()


def driver_co_resident(cuda, function, binding: dict[str, Any], multiprocessors: int) -> int:
    _bind(cuda)
    per_sm = ctypes.c_int()
    threads = binding["block_dim"][0] * binding["block_dim"][1] * binding["block_dim"][2]
    _check(cuda.cuOccupancyMaxActiveBlocksPerMultiprocessor(ctypes.byref(per_sm), function, threads,
                                                            binding.get("dynamic_smem_bytes", 0)), "occupancy query")
    return per_sm.value * multiprocessors


def device_multiprocessors(cuda) -> int:
    _bind(cuda)
    device, count = ctypes.c_int(), ctypes.c_int()
    _check(cuda.cuCtxGetDevice(ctypes.byref(device)), "current device")
    _check(cuda.cuDeviceGetAttribute(ctypes.byref(count), CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, device.value),
           "multiprocessor count")
    return count.value


def launch_cooperative(cuda, function, binding: dict[str, Any], parameters, counter: GridBarrierCounter,
                       multiprocessors: int, stream=None) -> None:
    """Zero the counter, check co-residency with the driver, and launch; the driver's refusal is a plan failure.
    ``parameters`` must already contain the counter's address where the kernel expects it."""
    check_driver_grid(cuda, function, binding, multiprocessors)
    _enqueue_cooperative(cuda, function, binding, parameters, counter, stream)


def check_driver_grid(cuda, function, binding, multiprocessors):
    blocks = grid_blocks(binding)
    capacity = driver_co_resident(cuda, function, binding, multiprocessors)
    if blocks > capacity:
        raise CooperativePlanRejected(f"cooperative: grid {blocks} exceeds the driver's co-resident {capacity}")
    return capacity


def _enqueue_cooperative(cuda, function, binding, parameters, counter, stream):
    counter.zero(stream)
    _launch_grid(cuda, function, binding, parameters, stream)


def _launch_grid(cuda, function, binding, parameters, stream):
    result = cuda.cuLaunchCooperativeKernel(function, *binding["grid_dim"], *binding["block_dim"],
                                            binding.get("dynamic_smem_bytes", 0), stream, parameters)
    if result == CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE:
        raise CooperativePlanRejected("cooperative: the driver refused the grid (COOPERATIVE_LAUNCH_TOO_LARGE)")
    _check(result, "cuLaunchCooperativeKernel")


def launch_with_private_counter(cuda, function, binding, public_parameters, stream):
    """Stream-order the counter's lifetime, including when captured by a CUDA graph."""
    cuda.cuMemAllocAsync.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_size_t, ctypes.c_void_p]
    cuda.cuMemAllocAsync.restype = ctypes.c_int
    cuda.cuMemFreeAsync.argtypes = [ctypes.c_uint64, ctypes.c_void_p]
    cuda.cuMemFreeAsync.restype = ctypes.c_int
    counter = ctypes.c_uint64()
    _check(cuda.cuMemAllocAsync(ctypes.byref(counter), COUNTER_BYTES, stream), "allocate grid-barrier counter")
    try:
        if counter.value % COUNTER_ALIGNMENT:
            raise RuntimeError("grid-barrier counter is not 128-byte aligned")
        parameters = (ctypes.c_void_p * (len(public_parameters) + 1))(*public_parameters, ctypes.addressof(counter))
        _check(cuda.cuMemsetD32Async(counter.value, 0, COUNTER_BYTES // 4, stream), "zero grid-barrier counter")
        _launch_grid(cuda, function, binding, parameters, stream)
    finally:
        _check(cuda.cuMemFreeAsync(counter.value, stream), "release grid-barrier counter")


class ResidentCooperativeLaunch:
    """One captured stage, with a distinct counter kept alive through graph replay."""

    def __init__(self, cuda, function, receipt, profile, variables):
        self.cuda, self.function, self.binding = cuda, function, receipt["binding"]
        self.multiprocessors = device_multiprocessors(cuda)
        self.occupancy = check_cooperative_grid(profile, receipt, self.binding, self.multiprocessors)
        capacity = check_driver_grid(cuda, function, self.binding, self.multiprocessors)
        self.occupancy["driver_co_resident_capacity"] = capacity
        self.counter = GridBarrierCounter(cuda)
        self.variables = [*variables, self.counter.pointer]
        self.parameters = (ctypes.c_void_p * len(self.variables))(
            *(ctypes.addressof(value) for value in self.variables))

    def __call__(self, stream):
        _enqueue_cooperative(self.cuda, self.function, self.binding, self.parameters, self.counter, stream)

    def close(self):
        self.counter.free()


class LaunchWatchdog:
    """Ends the process if the guarded region outlives ``seconds`` (a hung grid barrier holds the GPU otherwise).

    Usage: ``with LaunchWatchdog(label): launch; synchronize``. On expiry it appends a JSON line to
    ``KCERT_COOPERATIVE_WATCHDOG_LOG`` (if set), prints it to stderr and calls ``os._exit``; the GPU lock is a
    flock of this process and is released when it exits."""

    def __init__(self, label: str, seconds: float = DEFAULT_WATCHDOG_SECONDS, exit=os._exit):
        self.label, self.seconds, self._exit = label, seconds, exit
        self._done = threading.Event()
        self._thread = None
        self.fired = False

    def _watch(self) -> None:
        if self._done.wait(self.seconds):
            return
        self.fired = True
        record = {"watchdog": "cooperative-launch", "label": self.label, "seconds": self.seconds,
                  "pid": os.getpid(), "time": time.time()}
        line = json.dumps(record)
        log = os.environ.get("KCERT_COOPERATIVE_WATCHDOG_LOG")
        if log:
            with Path(log).open("a") as handle:
                handle.write(line + "\n")
        print("cooperative launch watchdog expired: " + line, file=sys.stderr, flush=True)
        self._exit(WATCHDOG_EXIT_CODE)

    def __enter__(self):
        self._thread = threading.Thread(target=self._watch, daemon=True)
        self._thread.start()
        return self

    def __exit__(self, *exc):
        self._done.set()
        return False
